import Orgchem.Molecule

namespace Orgchem
namespace Molecule

/-- Return the element of atom `i`, if `i` is in bounds. -/
def elemAt? (m : Molecule) (i : Nat) : Option Element :=
  m.atoms[i]?.map (·.elem)

/-- Return the bond order between `u` and `v`, if a bond connects them. -/
def bondBetween (m : Molecule) (u v : Nat) : Option BondOrder :=
  (m.bonds.find? (fun b => b.connects u v)).map (·.order)

/-- Check whether `u` and `v` are connected by a bond of exact order `ord`. -/
def hasBond (m : Molecule) (u v : Nat) (ord : BondOrder) : Bool :=
  m.bonds.any (fun b => b.connects u v && b.order == ord)

/-- Neighbors of atom `i` as `(neighborIndex, bondOrder)` pairs. -/
def neighbors (m : Molecule) (i : Nat) : List (Nat × BondOrder) :=
  m.bonds.filterMap fun b =>
    if b.u == i then some (b.v, b.order)
    else if b.v == i then some (b.u, b.order)
    else none

/-- Neighbors of atom `i` having element `e` connected by bond order `ord`. -/
def neighborsOf (m : Molecule) (i : Nat) (e : Element) (ord : BondOrder) : List Nat :=
  (m.neighbors i).filterMap fun (j, o) =>
    if o == ord && m.elemAt? j == some e then some j else none

/-! ### Functional Group Subgraph Predicates -/

/-- Hydroxyl group (`C-O-H`) witnessed by atom indices `(oIdx, hIdx)`. -/
def isHydroxylAtBool (m : Molecule) (oIdx hIdx : Nat) : Bool :=
  m.elemAt? oIdx == some .O &&
  m.elemAt? hIdx == some .H &&
  m.hasBond oIdx hIdx .single &&
  !(m.neighborsOf oIdx .C .single).isEmpty

def IsHydroxylAt (m : Molecule) (oIdx hIdx : Nat) : Prop :=
  m.isHydroxylAtBool oIdx hIdx = true

instance instDecidableIsHydroxylAt (m : Molecule) (oIdx hIdx : Nat) :
    Decidable (m.IsHydroxylAt oIdx hIdx) := by
  unfold IsHydroxylAt
  infer_instance

/-- Acidic proton incompatible with Grignard reagents:
covers `O-H`, `N-H`, `S-H`, and terminal alkynes `C≡C-H`. -/
def isAcidicProtonAtBool (m : Molecule) (xIdx hIdx : Nat) : Bool :=
  m.elemAt? hIdx == some .H &&
  m.hasBond xIdx hIdx .single &&
  match m.elemAt? xIdx with
  | some .O => true
  | some .N => true
  | some .S => true
  | some .C => !(m.neighborsOf xIdx .C .triple).isEmpty
  | _       => false

def IsAcidicProtonAt (m : Molecule) (xIdx hIdx : Nat) : Prop :=
  m.isAcidicProtonAtBool xIdx hIdx = true

instance instDecidableIsAcidicProtonAt (m : Molecule) (xIdx hIdx : Nat) :
    Decidable (m.IsAcidicProtonAt xIdx hIdx) := by
  unfold IsAcidicProtonAt
  infer_instance

/-- Every hydroxyl group is an acidic proton. -/
theorem isHydroxylAt_implies_acidicProton (m : Molecule) (oIdx hIdx : Nat)
    (h : m.IsHydroxylAt oIdx hIdx) : m.IsAcidicProtonAt oIdx hIdx := by
  unfold IsHydroxylAt isHydroxylAtBool at h
  unfold IsAcidicProtonAt isAcidicProtonAtBool
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨hO, hH⟩, hBond⟩, _⟩
  refine ⟨⟨hH, hBond⟩, ?_⟩
  cases hE : m.elemAt? oIdx with
  | none => simp [hE] at hO
  | some e => cases e <;> (simp [hE] at hO ⊢; try exact absurd hO (by decide))

/-- Find all `(heteroatomIdx, protonIdx)` pairs of acidic protons in `m`. -/
def findAcidicProtons (m : Molecule) : List (Nat × Nat) :=
  let n := m.atoms.length
  (List.range n).flatMap fun x =>
    (List.range n).filterMap fun h =>
      if m.isAcidicProtonAtBool x h then some (x, h) else none

/-- Existential predicate: `m` contains at least one acidic proton. -/
def HasAcidicProton (m : Molecule) : Prop :=
  ∃ x h, x < m.atoms.length ∧ h < m.atoms.length ∧ m.IsAcidicProtonAt x h

theorem findAcidicProtons_nonempty_iff (m : Molecule) :
    !(m.findAcidicProtons.isEmpty) = true ↔ m.HasAcidicProton := by
  unfold findAcidicProtons HasAcidicProton IsAcidicProtonAt
  constructor
  · intro hne
    cases hlist : ((List.range m.atoms.length).flatMap fun x =>
        (List.range m.atoms.length).filterMap fun h =>
          if m.isAcidicProtonAtBool x h then some (x, h) else none) with
    | nil => simp [hlist] at hne
    | cons p ps =>
      have hmem : p ∈ (List.range m.atoms.length).flatMap fun x =>
          (List.range m.atoms.length).filterMap fun h =>
            if m.isAcidicProtonAtBool x h then some (x, h) else none := by
        rw [hlist]
        exact List.mem_cons_self ..
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hmem2⟩
      rw [List.mem_range] at hx
      rw [List.mem_filterMap] at hmem2
      rcases hmem2 with ⟨h, hh, hsome⟩
      rw [List.mem_range] at hh
      cases hcond : m.isAcidicProtonAtBool x h with
      | false => simp [hcond] at hsome
      | true => exact ⟨x, h, hx, hh, hcond⟩
  · rintro ⟨x, h, hx, hh, hcond⟩
    have hmem : (x, h) ∈ (List.range m.atoms.length).flatMap fun x' =>
        (List.range m.atoms.length).filterMap fun h' =>
          if m.isAcidicProtonAtBool x' h' then some (x', h') else none := by
      rw [List.mem_flatMap]
      refine ⟨x, List.mem_range.mpr hx, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨h, List.mem_range.mpr hh, ?_⟩
      simp [hcond]
    cases hlist : ((List.range m.atoms.length).flatMap fun x' =>
        (List.range m.atoms.length).filterMap fun h' =>
          if m.isAcidicProtonAtBool x' h' then some (x', h') else none) with
    | nil => rw [hlist] at hmem; cases hmem
    | cons _ _ => rfl

instance instDecidableHasAcidicProton (m : Molecule) : Decidable m.HasAcidicProton :=
  decidable_of_iff (!(m.findAcidicProtons.isEmpty) = true) (findAcidicProtons_nonempty_iff m)

/-- Ketone carbonyl (`R-C(=O)-R'`, two carbon single-bond neighbors on C) at `(cIdx, oIdx)`. -/
def isKetoneCarbonylAtBool (m : Molecule) (cIdx oIdx : Nat) : Bool :=
  m.elemAt? cIdx == some .C &&
  m.elemAt? oIdx == some .O &&
  m.hasBond cIdx oIdx .double &&
  (m.neighborsOf cIdx .C .single).length == 2

def IsKetoneCarbonylAt (m : Molecule) (cIdx oIdx : Nat) : Prop :=
  m.isKetoneCarbonylAtBool cIdx oIdx = true

instance instDecidableIsKetoneCarbonylAt (m : Molecule) (cIdx oIdx : Nat) :
    Decidable (m.IsKetoneCarbonylAt cIdx oIdx) := by
  unfold IsKetoneCarbonylAt
  infer_instance

/-- Silyl ether protecting group (`C-O-Si`) witnessed by `(oIdx, siIdx)`. -/
def isSilylEtherAtBool (m : Molecule) (oIdx siIdx : Nat) : Bool :=
  m.elemAt? oIdx == some .O &&
  m.elemAt? siIdx == some .Si &&
  m.hasBond oIdx siIdx .single &&
  !(m.neighborsOf oIdx .C .single).isEmpty

def IsSilylEtherAt (m : Molecule) (oIdx siIdx : Nat) : Prop :=
  m.isSilylEtherAtBool oIdx siIdx = true

instance instDecidableIsSilylEtherAt (m : Molecule) (oIdx siIdx : Nat) :
    Decidable (m.IsSilylEtherAt oIdx siIdx) := by
  unfold IsSilylEtherAt
  infer_instance

end Molecule
end Orgchem
