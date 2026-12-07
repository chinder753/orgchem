import Orgchem.Molecule

namespace Orgchem

open Molecule

/-- Nominal monoisotopic atomic mass (integer mass of the most abundant stable isotope). -/
def Element.nominalMass : Element → Nat
  | .H  => 1
  | .C  => 12
  | .N  => 14
  | .O  => 16
  | .F  => 19
  | .Mg => 24
  | .Si => 28
  | .P  => 31
  | .S  => 32
  | .Cl => 35
  | .Br => 79
  | .I  => 127

/-- Nominal molecular weight (sum of nominal atomic masses). -/
def Molecule.nominalMass (m : Molecule) : Nat :=
  (m.atoms.map (fun a => a.elem.nominalMass)).sum

namespace MassSpec

/-- Key parity invariant across all organic elements:
`nominalMass + valenceElectrons` is odd iff the element is nitrogen (`.N`)!
(Because H, F, Cl, Br, I, P have odd mass AND odd valence; C, O, Mg, Si, S have even mass AND even valence;
only N has even mass `14` and odd valence `5`.) -/
theorem element_mass_valence_parity (e : Element) :
    (e.nominalMass + e.valenceElectrons) % 2 = if e == .N then 1 else 0 := by
  cases e <;> rfl

theorem sum_mass_plus_valence_mod2 (atoms : List Atom) :
    ((atoms.map (fun a => a.elem.nominalMass)).sum +
     (atoms.map (fun a => a.elem.valenceElectrons)).sum) % 2 =
    (atoms.filter (fun a => a.elem == .N)).length % 2 := by
  induction atoms with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have hp := element_mass_valence_parity a.elem
    cases hN : (a.elem == .N) with
    | true =>
      simp only [hN, ↓reduceIte, List.length_cons] at hp ⊢
      omega
    | false =>
      simp only [hN, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      omega

/-- **Universal Nitrogen Rule**:
For any valid, electrically neutral organic molecule (containing any combination of
C, H, N, O, F, Cl, Br, I, P, S, Si, Mg), the nominal molecular mass is odd if and only if
the molecule contains an odd number of nitrogen atoms (`nominalMass % 2 = countElement .N % 2`). -/
theorem nitrogen_rule (m : Molecule) (hValid : m.ValidMolecule) (hNeutral : m.netCharge = 0) :
    m.nominalMass % 2 = m.countElement .N % 2 := by
  have heven := even_valence_minus_charge m hValid
  rw [hNeutral, Int.sub_zero] at heven
  have hvalEven : m.totalNeutralValence % 2 = 0 := by omega
  have hsum := sum_mass_plus_valence_mod2 m.atoms
  unfold Molecule.nominalMass Molecule.countElement
  unfold Molecule.totalNeutralValence at hvalEven
  omega

/-- Equivalent odd/odd formulation of the Nitrogen Rule. -/
theorem nitrogen_rule_odd_iff (m : Molecule) (hValid : m.ValidMolecule) (hNeutral : m.netCharge = 0) :
    m.nominalMass % 2 = 1 ↔ m.countElement .N % 2 = 1 := by
  rw [nitrogen_rule m hValid hNeutral]

end MassSpec
end Orgchem
