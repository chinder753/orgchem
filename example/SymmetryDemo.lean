import Orgchem

namespace SymmetryDemo

open Orgchem
open Orgchem.Molecule
open Orgchem.Symmetry

-- 1. ¹³C NMR chemically inequivalent signal counts via automorphism orbits
theorem acetone_13c_signals :
    carbon13NMRSignals (mol!"CC(=O)C") = 2 := by decide

theorem pentanone3_13c_signals :
    carbon13NMRSignals (mol!"CCC(=O)CC") = 3 := by decide

theorem methylbutanone_13c_signals :
    carbon13NMRSignals (mol!"CC(=O)C(C)C") = 4 := by decide

theorem pentanone2_13c_signals :
    carbon13NMRSignals (mol!"CCCC(=O)C") = 5 := by decide

theorem cyclohexanone_13c_signals :
    carbon13NMRSignals (mol!"O=C1CCCCC1") = 4 := by decide

theorem pinacolone_13c_signals :
    carbon13NMRSignals (mol!"CC(=O)C(C)(C)C") = 4 := by decide

-- 2. Unique C5H10O ketone identification from ¹³C NMR signal count = 3
def c5h10oKetones : List (String × Molecule) :=
  [ ("3-pentanone", mol!"CCC(=O)CC")
  , ("3-methyl-2-butanone", mol!"CC(=O)C(C)C")
  , ("2-pentanone", mol!"CCCC(=O)C")
  ]

theorem unique_c5h10o_ketone_with_3_signals :
    filterByCarbon13NMR c5h10oKetones 3 = ["3-pentanone"] := by decide

-- 3. Explicit MolEquiv isomorphism example (acetone with swapped methyl indices 0 <-> 2)
private def mkC : Atom := { elem := .C, lonePairs := 0, formalCharge := 0 }
private def mkO : Atom := { elem := .O, lonePairs := 2, formalCharge := 0 }

def skeleton1 : Molecule :=
  { atoms := [mkC, mkC, mkC, mkO]
    bonds := [⟨0, 1, .single⟩, ⟨1, 2, .single⟩, ⟨1, 3, .double⟩] }

def skeleton2 : Molecule :=
  { atoms := [mkC, mkC, mkC, mkO]
    bonds := [⟨2, 1, .single⟩, ⟨1, 0, .single⟩, ⟨1, 3, .double⟩] }

private def swap02 (i : Nat) : Nat :=
  if i == 0 then 2 else if i == 2 then 0 else i

theorem skeleton1_equiv_skeleton2 : MolEquiv skeleton1 skeleton2 := by
  refine ⟨{
    toFun := swap02
    invFun := swap02
    len_eq := rfl
    toFun_lt := by
      intro i hi
      simp only [skeleton1, skeleton2, List.length_cons, List.length_nil] at hi ⊢
      rcases i with _ | _ | _ | _ | k <;> simp [swap02] <;> omega
    invFun_lt := by
      intro j hj
      simp only [skeleton1, skeleton2, List.length_cons, List.length_nil] at hj ⊢
      rcases j with _ | _ | _ | _ | k <;> simp [swap02] <;> omega
    left_inv := by
      intro i hi
      simp only [skeleton1, List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | _ | k <;> simp [swap02] <;> omega
    right_inv := by
      intro j hj
      simp only [skeleton2, List.length_cons, List.length_nil] at hj
      rcases j with _ | _ | _ | _ | k <;> simp [swap02] <;> omega
    preserves_atom := by
      intro i hi
      simp only [skeleton1, List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | _ | k <;> simp [swap02, skeleton1, skeleton2] <;> omega
    preserves_bond := by
      intro u v hu hv
      simp only [skeleton1, List.length_cons, List.length_nil] at hu hv
      rcases u with _ | _ | _ | _ | ku <;> rcases v with _ | _ | _ | _ | kv <;>
        (try omega) <;> decide
  }⟩

end SymmetryDemo
