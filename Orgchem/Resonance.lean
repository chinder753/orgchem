import Orgchem.Molecule
import Orgchem.Substructure
import Orgchem.ArrowPush

namespace Orgchem
namespace Resonance

open Molecule
open ArrowPush

/-- Two molecules share the same σ-bond connectivity skeleton (same element sequence
and identical set of bonded atom pairs, allowing π-bond orders and lone pairs to shift). -/
def SameSigmaSkeleton (m₁ m₂ : Molecule) : Prop :=
  m₁.atoms.map (·.elem) = m₂.atoms.map (·.elem) ∧
  (∀ b ∈ m₁.bonds, (m₂.bondBetween b.u b.v).isSome = true) ∧
  (∀ b ∈ m₂.bonds, (m₁.bondBetween b.u b.v).isSome = true)

instance instDecidableSameSigmaSkeleton (m₁ m₂ : Molecule) :
    Decidable (SameSigmaSkeleton m₁ m₂) := by
  unfold SameSigmaSkeleton
  infer_instance

private theorem bond_connects_symm (b : Bond) (u v : Nat) :
    b.connects u v = b.connects v u := by
  unfold Bond.connects
  cases (b.u == u) <;> cases (b.v == v) <;> cases (b.u == v) <;> cases (b.v == u) <;> rfl

private theorem bondBetween_symm (m : Molecule) (u v : Nat) :
    m.bondBetween u v = m.bondBetween v u := by
  unfold Molecule.bondBetween
  congr 1
  congr 1
  funext b
  exact bond_connects_symm b u v

private theorem bondBetween_self_isSome {m : Molecule} {b : Bond} (hb : b ∈ m.bonds) :
    (m.bondBetween b.u b.v).isSome = true := by
  unfold Molecule.bondBetween
  have haux : ∀ bs : List Bond, b ∈ bs →
      ∃ b', bs.find? (fun x => x.connects b.u b.v) = some b' := by
    intro bs hmem
    induction bs with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.find?]
      cases hc : x.connects b.u b.v with
      | true => exact ⟨x, rfl⟩
      | false =>
        cases hmem with
        | head =>
          have htrue : b.connects b.u b.v = true := by
            simp [Bond.connects]
          rw [hc] at htrue
          cases htrue
        | tail _ hmem' => exact ih hmem'
  rcases haux m.bonds hb with ⟨b', hfind⟩
  simp [hfind]

private theorem bondBetween_isSome_implies_exists {m : Molecule} {u v : Nat}
    (h : (m.bondBetween u v).isSome = true) :
    ∃ b ∈ m.bonds, b.connects u v = true := by
  unfold Molecule.bondBetween at h
  cases hfind : m.bonds.find? (fun b => b.connects u v) with
  | none => simp [hfind] at h
  | some b =>
    exact ⟨b, List.mem_of_find?_eq_some hfind, List.find?_some (p := fun (x : Bond) => Bond.connects x u v) hfind⟩

private theorem bondBetween_of_connects {m : Molecule} {b : Bond} {u v : Nat}
    (h1 : (m.bondBetween b.u b.v).isSome = true)
    (hc : b.connects u v = true) :
    (m.bondBetween u v).isSome = true := by
  unfold Bond.connects at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · rw [bondBetween_symm]
    exact h1

theorem SameSigmaSkeleton.refl (m : Molecule) : SameSigmaSkeleton m m :=
  ⟨rfl, fun _ hb => bondBetween_self_isSome hb, fun _ hb => bondBetween_self_isSome hb⟩

theorem SameSigmaSkeleton.symm {m₁ m₂ : Molecule} (h : SameSigmaSkeleton m₁ m₂) :
    SameSigmaSkeleton m₂ m₁ :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem SameSigmaSkeleton.trans {m₁ m₂ m₃ : Molecule}
    (h₁ : SameSigmaSkeleton m₁ m₂) (h₂ : SameSigmaSkeleton m₂ m₃) :
    SameSigmaSkeleton m₁ m₃ := by
  refine ⟨h₁.1.trans h₂.1, ?_, ?_⟩
  · intro b hb
    rcases bondBetween_isSome_implies_exists (h₁.2.1 b hb) with ⟨b', hb', hc⟩
    exact bondBetween_of_connects (h₂.2.1 b' hb') hc
  · intro b hb
    rcases bondBetween_isSome_implies_exists (h₂.2.2 b hb) with ⟨b', hb', hc⟩
    exact bondBetween_of_connects (h₁.2.2 b' hb') hc

/-- A single electron-delocalization step that preserves both electron/charge invariants
(`ArrowStep`) and the σ-bond skeleton (`SameSigmaSkeleton`). -/
def ResonanceStep (m₁ m₂ : Molecule) : Prop :=
  ArrowStep m₁ m₂ ∧ SameSigmaSkeleton m₁ m₂

/-- Equivalence relation relating canonical resonance contributors of the same species. -/
inductive ResonanceEquiv : Molecule → Molecule → Prop where
  | refl (m : Molecule) : ResonanceEquiv m m
  | step {m₁ m₂ : Molecule} (h : ResonanceStep m₁ m₂) : ResonanceEquiv m₁ m₂
  | symm {m₁ m₂ : Molecule} (h : ResonanceEquiv m₁ m₂) : ResonanceEquiv m₂ m₁
  | trans {m₁ m₂ m₃ : Molecule} (h₁ : ResonanceEquiv m₁ m₂) (h₂ : ResonanceEquiv m₂ m₃) :
      ResonanceEquiv m₁ m₃

/-! ### Resonance Equivalence Conservation Theorems -/

theorem ResonanceEquiv.preserves_elements {m₁ m₂ : Molecule} (h : ResonanceEquiv m₁ m₂) :
    m₂.atoms.map (·.elem) = m₁.atoms.map (·.elem) := by
  induction h with
  | refl _ => rfl
  | step hs => exact hs.1.preserves_elements
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem ResonanceEquiv.preserves_netCharge {m₁ m₂ : Molecule} (h : ResonanceEquiv m₁ m₂) :
    m₂.netCharge = m₁.netCharge := by
  induction h with
  | refl _ => rfl
  | step hs => exact hs.1.preserves_netCharge
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem ResonanceEquiv.preserves_totalElectrons {m₁ m₂ : Molecule} (h : ResonanceEquiv m₁ m₂) :
    m₂.totalElectrons = m₁.totalElectrons := by
  induction h with
  | refl _ => rfl
  | step hs => exact hs.1.preserves_totalElectrons
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem ResonanceEquiv.preserves_sigmaSkeleton {m₁ m₂ : Molecule} (h : ResonanceEquiv m₁ m₂) :
    SameSigmaSkeleton m₁ m₂ := by
  induction h with
  | refl m => exact SameSigmaSkeleton.refl m
  | step hs => exact hs.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Concrete Resonance Example: Formate Anion (`[O-]C=O` ↔ `O=C[O-]`) -/

/-- Formate contributor 1 (`[O-]C=O`): atom `0` = O⁻, `1` = C, `2` = O, `3` = H. -/
def formate1 : Molecule :=
  { atoms :=
      [ { elem := .O, lonePairs := 3, formalCharge := -1 }
      , { elem := .C, lonePairs := 0, formalCharge := 0 }
      , { elem := .O, lonePairs := 2, formalCharge := 0 }
      , { elem := .H, lonePairs := 0, formalCharge := 0 }
      ]
    bonds := [ ⟨0, 1, .single⟩, ⟨1, 2, .double⟩, ⟨1, 3, .single⟩ ] }

/-- Formate contributor 2 (`O=C[O-]`) produced by concerted electron delocalization `O⁻ → C=O → O⁻`. -/
def formate2 : Molecule :=
  match concertedPush formate1 0 1 2 with
  | some m => m
  | none => formate1

theorem formate_resonance_equiv : ResonanceEquiv formate1 formate2 := by
  apply ResonanceEquiv.step
  refine ⟨?_, by decide⟩
  apply ArrowStep.concertedPush 0 1 2
  decide

end Resonance
end Orgchem
