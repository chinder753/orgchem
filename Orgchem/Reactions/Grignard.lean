import Orgchem.Molecule
import Orgchem.Substructure
import Orgchem.ArrowPush

namespace Orgchem
namespace Reactions
namespace Grignard

open Molecule ArrowPush

/-! ### 1. Substrate: 4-hydroxybutan-2-one (`CH3-C(=O)-CH2-CH2-OH`) -/

/-- Neutral atom helper constructors for readable molecule definitions. -/
private def mkC : Atom := { elem := .C, lonePairs := 0, formalCharge := 0 }
private def mkH : Atom := { elem := .H, lonePairs := 0, formalCharge := 0 }
private def mkO : Atom := { elem := .O, lonePairs := 2, formalCharge := 0 }
private def mkSi : Atom := { elem := .Si, lonePairs := 0, formalCharge := 0 }
private def mkCarbanion : Atom := { elem := .C, lonePairs := 1, formalCharge := -1 }

/-- 4-hydroxybutan-2-one (`CH3-C(=O)-CH2-CH2-OH`, formula `C4H8O2`).
Contains both a ketone carbonyl (`C1=O4`) and a free hydroxyl group (`O5-H13`).
- `0`: C1 (methyl)
- `1`: C2 (ketone carbonyl carbon)
- `2`: C3 (CH2)
- `3`: C4 (CH2-OH)
- `4`: O (ketone oxygen)
- `5`: O (hydroxyl oxygen)
- `6, 7, 8`: H on C1
- `9, 10`: H on C3
- `11, 12`: H on C4
- `13`: H on hydroxyl O5 -/
def hydroxyKetone : Molecule :=
  { atoms :=
      [ mkC, mkC, mkC, mkC   -- 0..3: C1..C4
      , mkO, mkO             -- 4: ketone O, 5: hydroxyl O
      , mkH, mkH, mkH        -- 6..8: H on C1
      , mkH, mkH             -- 9..10: H on C3
      , mkH, mkH             -- 11..12: H on C4
      , mkH                  -- 13: hydroxyl H
      ]
    bonds :=
      [ ⟨0, 1, .single⟩, ⟨1, 2, .single⟩, ⟨2, 3, .single⟩
      , ⟨1, 4, .double⟩
      , ⟨3, 5, .single⟩, ⟨5, 13, .single⟩
      , ⟨0, 6, .single⟩, ⟨0, 7, .single⟩, ⟨0, 8, .single⟩
      , ⟨2, 9, .single⟩, ⟨2, 10, .single⟩
      , ⟨3, 11, .single⟩, ⟨3, 12, .single⟩
      ] }

theorem hydroxyKetone_valid : hydroxyKetone.ValidMolecule := by decide
theorem hydroxyKetone_ketone : hydroxyKetone.IsKetoneCarbonylAt 1 4 := by decide
theorem hydroxyKetone_hydroxyl : hydroxyKetone.IsHydroxylAt 5 13 := by decide
theorem hydroxyKetone_has_acidicProton : hydroxyKetone.HasAcidicProton := by decide

/-! ### 2. Compile-Time Type-Checked Grignard Rule & Diagnostic Checker -/

/-- Diagnostic result suitable for feeding back to an LLM retrosynthesis planner. -/
inductive GrignardCheckResult where
  | compatible
  | rejected (acidicSites : List (Nat × Nat)) (message : String)
  deriving Repr, DecidableEq

/-- Inspect a substrate for acidic protons incompatible with Grignard reagents. -/
def checkGrignardCompatibility (m : Molecule) : GrignardCheckResult :=
  let sites := m.findAcidicProtons
  if sites.isEmpty then
    .compatible
  else
    let locStr := String.intercalate ", " (sites.map fun (x, h) => s!"(atom #{x} - H #{h})")
    .rejected sites
      s!"Type error: incompatible acidic proton(s) found at {locStr}. Protect before applying Grignard reagent."

theorem checkGrignardCompatibility_compatible_iff (m : Molecule) :
    checkGrignardCompatibility m = .compatible ↔ ¬ m.HasAcidicProton := by
  unfold checkGrignardCompatibility
  have hiff := m.findAcidicProtons_nonempty_iff
  cases hEmpty : m.findAcidicProtons.isEmpty with
  | true =>
    simp only [hEmpty, ↓reduceIte, true_iff]
    intro hHas
    have hne := hiff.mpr hHas
    simp [hEmpty] at hne
  | false =>
    simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, Classical.not_not]
    exact hiff.mp (by simp [hEmpty])

/-- **Typed Methyl Grignard Addition (`1. MeMgBr; 2. H3O+`) onto a Ketone**.
The proof argument `_hNoAcidic : ¬ m.HasAcidicProton` is a **compile-time type constraint**:
Lean refuses to accept any invocation on a substrate containing an unprotected `-OH`, `-NH`, `-SH`, or terminal alkyne. -/
def applyMethylGrignard
    (m : Molecule)
    (cIdx oIdx : Nat)
    (_hValid : m.ValidMolecule)
    (_hKetone : m.IsKetoneCarbonylAt cIdx oIdx)
    (_hNoAcidic : ¬ m.HasAcidicProton) : Molecule :=
  let base := m.atoms.length
  -- New atoms: base = H (for O-H workup), base+1 = C (methyl), base+2..base+4 = 3 H on methyl
  let atoms' := m.atoms ++ [mkH, mkC, mkH, mkH, mkH]
  let bondsDowngraded := m.bonds.map fun b =>
    if b.connects cIdx oIdx && b.order == .double then { b with order := .single } else b
  let bonds' := bondsDowngraded ++
    [ ⟨oIdx, base, .single⟩
    , ⟨cIdx, base + 1, .single⟩
    , ⟨base + 1, base + 2, .single⟩
    , ⟨base + 1, base + 3, .single⟩
    , ⟨base + 1, base + 4, .single⟩
    ]
  { atoms := atoms', bonds := bonds' }

/-- **Compile-time Anti-Hallucination Theorem**:
No proof of `¬ hydroxyKetone.HasAcidicProton` can exist, so calling `applyMethylGrignard`
directly on unprotected `hydroxyKetone` is logically impossible. -/
theorem direct_grignard_on_hydroxyKetone_impossible :
    ¬ (¬ hydroxyKetone.HasAcidicProton) :=
  fun h => h hydroxyKetone_has_acidicProton

/-! ### 3. Verified 3-Step Synthesis: Silyl Protection → Grignard → Deprotection -/

/-- **Step 1: Silyl Protection (`-OH` → `-O-SiH3`, compact model of TBS protection)**.
Replaces hydroxyl proton `hIdx` bonded to `oIdx` with a `SiH3` protecting group. -/
def protectHydroxylSilyl
    (m : Molecule)
    (oIdx hIdx : Nat)
    (_hHydroxyl : m.IsHydroxylAt oIdx hIdx) : Molecule :=
  let base := m.atoms.length
  let atoms1 := modifyAt m.atoms hIdx (fun _ => mkSi)
  let atoms' := atoms1 ++ [mkH, mkH, mkH]
  let bonds' := m.bonds ++
    [ ⟨hIdx, base, .single⟩
    , ⟨hIdx, base + 1, .single⟩
    , ⟨hIdx, base + 2, .single⟩
    ]
  { atoms := atoms', bonds := bonds' }

/-- Silyl-protected 4-hydroxybutan-2-one (`C4H10O2Si`). -/
def protectedKetone : Molecule :=
  protectHydroxylSilyl hydroxyKetone 5 13 hydroxyKetone_hydroxyl

theorem protectedKetone_valid : protectedKetone.ValidMolecule := by decide
theorem protectedKetone_ketone : protectedKetone.IsKetoneCarbonylAt 1 4 := by decide
theorem protectedKetone_silylEther : protectedKetone.IsSilylEtherAt 5 13 := by decide
theorem protectedKetone_no_acidicProton : ¬ protectedKetone.HasAcidicProton := by decide

/-- **Step 2: Methyl Grignard Addition on Protected Substrate**.
Now `protectedKetone_no_acidicProton` satisfies the type constraint! -/
def protectedTertiaryAlcohol : Molecule :=
  applyMethylGrignard
    protectedKetone 1 4
    protectedKetone_valid
    protectedKetone_ketone
    protectedKetone_no_acidicProton

theorem protectedTertiaryAlcohol_valid : protectedTertiaryAlcohol.ValidMolecule := by decide
theorem protectedTertiaryAlcohol_new_hydroxyl : protectedTertiaryAlcohol.IsHydroxylAt 4 17 := by decide
theorem protectedTertiaryAlcohol_silyl_intact : protectedTertiaryAlcohol.IsSilylEtherAt 5 13 := by decide

/-- **Step 3: Fluoride Deprotection (`TBAF`, `-O-SiH3` → `-OH`)**.
Restores the hydroxyl proton at `siIdx` and removes the three silyl hydrogens. -/
def deprotectSilylSimple
    (m : Molecule)
    (oIdx siIdx : Nat)
    (_hSilyl : m.IsSilylEtherAt oIdx siIdx) : Molecule :=
  let siHydrogens := m.neighborsOf siIdx .H .single
  -- Replace Si with H, and keep only atoms/bonds not involving the removed Si-H hydrogens
  -- Here we build the clean deprotected molecule by remapping surviving indices.
  let surviving := (List.range m.atoms.length).filter (fun i => !(siHydrogens.contains i))
  let newIndex (oldIdx : Nat) : Option Nat :=
    surviving.idxOf? oldIdx
  let atoms' := surviving.filterMap fun i =>
    if i == siIdx then some mkH else m.atoms[i]?
  let bonds' := m.bonds.filterMap fun b =>
    match newIndex b.u, newIndex b.v with
    | some u', some v' => some { b with u := u', v := v' }
    | _, _ => none
  { atoms := atoms', bonds := bonds' }

/-- Final target product: **3-methylbutane-1,3-diol** (`C5H12O2`). -/
def targetDiol : Molecule :=
  deprotectSilylSimple protectedTertiaryAlcohol 5 13 protectedTertiaryAlcohol_silyl_intact

theorem targetDiol_valid : targetDiol.ValidMolecule := by decide
theorem targetDiol_formula : targetDiol.formula = "C5H12O2" := by decide
theorem targetDiol_both_hydroxyls :
    targetDiol.IsHydroxylAt 4 14 ∧ targetDiol.IsHydroxylAt 5 13 := by decide

/-! ### 4. Bonus: Arrow-Pushing Mechanism Verification of the Nucleophilic Attack Step -/

/-- Combined reactant state: `protectedKetone` (indices `0..16`) + `CH3-` carbanion (indices `17..20`).
- `17`: nucleophilic carbanion carbon `C:` (1 LP, -1 FC)
- `18, 19, 20`: three H atoms on the methyl carbanion -/
def grignardAttackReactants : Molecule :=
  { atoms := protectedKetone.atoms ++ [mkCarbanion, mkH, mkH, mkH]
    bonds := protectedKetone.bonds ++
      [ ⟨17, 18, .single⟩, ⟨17, 19, .single⟩, ⟨17, 20, .single⟩ ] }

theorem grignardAttackReactants_valid : grignardAttackReactants.ValidMolecule := by decide

/-- Concerted two-arrow nucleophilic attack: `Me:` (`17`) attacks ketone `C` (`1`),
pushing the `C=O` π-bond onto ketone `O` (`4`) to form the tetrahedral alkoxide intermediate. -/
def grignardAttackResult : Option Molecule :=
  concertedPush grignardAttackReactants 17 1 4

/-- Extract the verified alkoxide intermediate produced by `concertedPush`. -/
def alkoxideIntermediate : Molecule :=
  match grignardAttackResult with
  | some m => m
  | none => grignardAttackReactants

theorem grignardAttack_step : ArrowStep grignardAttackReactants alkoxideIntermediate := by
  apply ArrowStep.concertedPush 17 1 4
  decide

/-- From our general `ArrowStep` conservation theorems, element count, net charge (-1),
total electrons, and molecular validity are automatically preserved! -/
theorem grignardAttack_preserves_charge :
    alkoxideIntermediate.netCharge = -1 := by
  rw [grignardAttack_step.preserves_netCharge]
  decide

theorem grignardAttack_preserves_electrons :
    alkoxideIntermediate.totalElectrons = grignardAttackReactants.totalElectrons :=
  grignardAttack_step.preserves_totalElectrons

theorem grignardAttack_intermediate_valid :
    alkoxideIntermediate.ValidMolecule :=
  grignardAttack_step.valid_target

end Grignard
end Reactions
end Orgchem
