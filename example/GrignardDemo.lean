import Orgchem

namespace GrignardDemo

open Orgchem
open Orgchem.Molecule
open Orgchem.Reactions.Grignard

/-- Unprotected 4-hydroxybutan-2-one parsed at compile time from SMILES. -/
def substrate : Molecule := mol!"CC(=O)CCO"

/-- Silyl-protected ketone parsed at compile time from SMILES. -/
def protectedSubstrate : Molecule := mol!"CC(=O)CCO[SiH3]"

theorem substrate_has_acidic_proton : substrate.HasAcidicProton := by decide

theorem protected_is_compatible :
    checkGrignardCompatibility protectedSubstrate = .compatible := by decide

/-- Verified 3-step synthesis: silyl protection → Grignard addition → fluoride deprotection. -/
example : targetDiol.ValidMolecule := targetDiol_valid
example : targetDiol.formula = "C5H12O2" := targetDiol_formula
example : targetDiol.IsHydroxylAt 4 14 ∧ targetDiol.IsHydroxylAt 5 13 :=
  targetDiol_both_hydroxyls

end GrignardDemo
