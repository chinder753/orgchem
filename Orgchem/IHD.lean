import Orgchem.Molecule

namespace Orgchem

open Molecule

/-- Number of π bonds in `m`: a single bond contributes 0, double contributes 1, triple contributes 2. -/
def Molecule.piBondCount (m : Molecule) : Nat :=
  (m.bonds.map (fun b => b.order.toNat - 1)).sum

/-- Twice the Index of Hydrogen Deficiency (Degree of Unsaturation) from the molecular formula:
`2*IHD = 2*(C + Si) + 2 + (N + P) - (H + F + Cl + Br + I)`. -/
def Molecule.ihd2 (m : Molecule) : Int :=
  2 * ((m.countElement .C + m.countElement .Si : Nat) : Int) + 2 +
  ((m.countElement .N + m.countElement .P : Nat) : Int) -
  ((m.countElement .H + m.countElement .F + m.countElement .Cl + m.countElement .Br + m.countElement .I : Nat) : Int)

/-- Index of Hydrogen Deficiency (`IHD = ihd2 / 2`). -/
def Molecule.ihd (m : Molecule) : Int :=
  m.ihd2 / 2

namespace IHD

/-- Standard neutral covalent valence used in the classic IHD formula. -/
def standardValence : Element → Nat
  | .H  => 1
  | .C  => 4
  | .N  => 3
  | .O  => 2
  | .F  => 1
  | .Cl => 1
  | .Br => 1
  | .I  => 1
  | .P  => 3
  | .S  => 2
  | .Si => 4
  | .Mg => 2

/-- Every atom in `m` has bond-order sum equal to its standard neutral valence. -/
def StandardNeutralValence (m : Molecule) : Prop :=
  ∀ i (hi : i < m.atoms.length), m.bondOrderSum i = standardValence (m.atoms[i]'hi).elem

def checkStandardNeutralValence (m : Molecule) : Bool :=
  (List.range m.atoms.length).all fun i =>
    if hi : i < m.atoms.length then
      m.bondOrderSum i == standardValence (m.atoms[i]'hi).elem
    else true

theorem checkStandardNeutralValence_eq_true_iff (m : Molecule) :
    checkStandardNeutralValence m = true ↔ StandardNeutralValence m := by
  unfold checkStandardNeutralValence StandardNeutralValence
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have := h i hi
    simp [hi] at this
    exact this
  · intro h i hi
    simp [hi]
    exact h i hi

instance instDecidableStandardNeutralValence (m : Molecule) : Decidable (StandardNeutralValence m) :=
  decidable_of_iff (checkStandardNeutralValence m = true) (checkStandardNeutralValence_eq_true_iff m)

/-! ### Graph-Theoretic Unsaturation Theorem: `IHD = Rings + π-bonds` -/

theorem totalBondOrder_eq_bonds_plus_pi (m : Molecule) :
    m.totalBondOrder = m.bonds.length + m.piBondCount := by
  unfold Molecule.totalBondOrder Molecule.piBondCount
  induction m.bonds with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    cases b.order <;> simp [BondOrder.toNat] <;> omega

private def ind (b : Bool) : Int := if b then 1 else 0

private theorem filter_length_eq_sum_ind (atoms : List Atom) (e : Element) :
    ((atoms.filter (fun a => a.elem == e)).length : Int) =
      (atoms.map (fun a => ind (a.elem == e))).sum := by
  induction atoms with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases (a.elem == e) <;> simp [ind, ih] <;> omega

private theorem standardValence_minus_two_eq (e : Element) :
    (standardValence e : Int) - 2 =
      2 * (ind (e == .C) + ind (e == .Si)) +
      (ind (e == .N) + ind (e == .P)) -
      (ind (e == .H) + ind (e == .F) + ind (e == .Cl) + ind (e == .Br) + ind (e == .I)) := by
  cases e <;> rfl

private theorem sum_int_map_add'' {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_int_map_sub'' {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_int_map_two_mul {α : Type} (l : List α) (f : α → Int) :
    (l.map (fun x => 2 * f x)).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_standardValence_minus_two (atoms : List Atom) :
    (atoms.map (fun a => (standardValence a.elem : Int) - 2)).sum =
      2 * ((atoms.filter (fun a => a.elem == .C)).length +
           (atoms.filter (fun a => a.elem == .Si)).length : Int) +
      ((atoms.filter (fun a => a.elem == .N)).length +
       (atoms.filter (fun a => a.elem == .P)).length : Int) -
      ((atoms.filter (fun a => a.elem == .H)).length +
       (atoms.filter (fun a => a.elem == .F)).length +
       (atoms.filter (fun a => a.elem == .Cl)).length +
       (atoms.filter (fun a => a.elem == .Br)).length +
       (atoms.filter (fun a => a.elem == .I)).length : Int) := by
  have h1 : (atoms.map (fun a => (standardValence a.elem : Int) - 2)) =
      atoms.map (fun a =>
        2 * (ind (a.elem == .C) + ind (a.elem == .Si)) +
        (ind (a.elem == .N) + ind (a.elem == .P)) -
        (ind (a.elem == .H) + ind (a.elem == .F) + ind (a.elem == .Cl) + ind (a.elem == .Br) + ind (a.elem == .I))) := by
    apply List.map_congr_left
    intro a _
    exact standardValence_minus_two_eq a.elem
  rw [h1, sum_int_map_sub'', sum_int_map_add'', sum_int_map_two_mul]
  simp only [sum_int_map_add'']
  simp only [filter_length_eq_sum_ind]

private theorem sum_range_standardValence_eq (m : Molecule) (hval : StandardNeutralValence m) :
    ((List.range m.atoms.length).map (fun i => (m.bondOrderSum i : Int))).sum =
      (m.atoms.map (fun a => (standardValence a.elem : Int))).sum := by
  have hmap1 :
      (List.range m.atoms.length).map (fun i => (m.bondOrderSum i : Int)) =
      (List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then (standardValence (m.atoms[i]'hi).elem : Int) else 0) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [hi, dite_true, hval i hi]
  have hmap2 :
      m.atoms.map (fun a => (standardValence a.elem : Int)) =
      (List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then (standardValence (m.atoms[i]'hi).elem : Int) else 0) := by
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < m.atoms.length := by simpa using h1
      simp [hi]
  rw [hmap1, ← hmap2]

private theorem sum_map_const_two (atoms : List Atom) :
    (atoms.map (fun (_ : Atom) => (2 : Int))).sum = 2 * (atoms.length : Int) := by
  induction atoms with
  | nil => rfl
  | cons _ t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

private theorem sum_nat_cast_list (l : List Nat) :
    (l.map (fun (x : Nat) => (x : Int))).sum = (l.sum : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- **Fundamental Degree of Unsaturation Theorem**:
For any molecule with valid bond endpoints and standard neutral valences,
`2 * IHD` equals twice the topological cyclomatic number (`|E| - |V| + 1`, for a connected graph)
plus twice the number of π-bonds (`IHD = Rings + π-bonds` when connected). -/
theorem ihd2_eq_twice_rings_plus_pi (m : Molecule)
    (hb : m.ValidBondEndpoints) (hval : StandardNeutralValence m) :
    m.ihd2 = 2 * ((m.bonds.length : Int) - (m.atoms.length : Int) + 1 + (m.piBondCount : Int)) := by
  have hhs := handshaking_lemma m hb
  have hbo := totalBondOrder_eq_bonds_plus_pi m
  have hnat : ((List.range m.atoms.length).map (fun i => m.bondOrderSum i)).sum =
      2 * (m.bonds.length + m.piBondCount) := by
    rw [hhs, hbo]
  have hcast : ((List.range m.atoms.length).map (fun i => (m.bondOrderSum i : Int))).sum =
      2 * ((m.bonds.length : Int) + (m.piBondCount : Int)) := by
    have hmap : (List.range m.atoms.length).map (fun i => (m.bondOrderSum i : Int)) =
        ((List.range m.atoms.length).map (fun i => m.bondOrderSum i)).map (fun (x : Nat) => (x : Int)) := by
      rw [List.map_map]
      rfl
    rw [hmap, sum_nat_cast_list, hnat]
    omega
  rw [sum_range_standardValence_eq m hval] at hcast
  have hsub : (m.atoms.map (fun a => (standardValence a.elem : Int) - 2)).sum =
      (m.atoms.map (fun a => (standardValence a.elem : Int))).sum -
      (m.atoms.map (fun (_ : Atom) => (2 : Int))).sum :=
    sum_int_map_sub'' m.atoms (fun a => (standardValence a.elem : Int)) (fun _ => (2 : Int))
  rw [sum_map_const_two, hcast] at hsub
  have hspec := sum_standardValence_minus_two m.atoms
  unfold Molecule.ihd2 Molecule.countElement
  omega

end IHD
end Orgchem
