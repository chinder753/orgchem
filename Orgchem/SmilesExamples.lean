import Orgchem.Smiles
import Orgchem.Substructure
import Orgchem.Reactions.Grignard

namespace Orgchem
namespace SmilesExamples

open Molecule
open Orgchem.Smiles
open Orgchem.Reactions.Grignard

/-- Ethanol (`C2H6O`) compiled directly from SMILES. -/
def ethanol : Molecule := mol!"CCO"

theorem ethanol_valid : ethanol.ValidMolecule := by decide
theorem ethanol_formula : ethanol.formula = "C2H6O" := by decide

/-- 4-hydroxybutan-2-one (`C4H8O2`) compiled directly from SMILES. -/
def hydroxyKetoneSmiles : Molecule := mol!"CC(=O)CCO"

theorem hydroxyKetoneSmiles_valid : hydroxyKetoneSmiles.ValidMolecule := by decide
theorem hydroxyKetoneSmiles_formula : hydroxyKetoneSmiles.formula = "C4H8O2" := by decide
theorem hydroxyKetoneSmiles_has_acidicProton : hydroxyKetoneSmiles.HasAcidicProton := by decide

/-- Protected 4-hydroxybutan-2-one (`CC(=O)CCO[SiH3]`) compiled directly from SMILES. -/
def protectedKetoneSmiles : Molecule := mol!"CC(=O)CCO[SiH3]"

theorem protectedKetoneSmiles_valid : protectedKetoneSmiles.ValidMolecule := by decide
theorem protectedKetoneSmiles_formula : protectedKetoneSmiles.formula = "C4H10O2Si" := by decide
theorem protectedKetoneSmiles_no_acidicProton : ¬ protectedKetoneSmiles.HasAcidicProton := by decide
theorem protectedKetoneSmiles_grignard_compatible :
    checkGrignardCompatibility protectedKetoneSmiles = .compatible := by decide

/-- Cyclohexanone (`C6H10O`, ring closure `1`..`1`) compiled directly from SMILES. -/
def cyclohexanone : Molecule := mol!"O=C1CCCCC1"

theorem cyclohexanone_valid : cyclohexanone.ValidMolecule := by decide
theorem cyclohexanone_formula : cyclohexanone.formula = "C6H10O" := by decide

/-- Methyl carbanion (`[CH3-]`) compiled directly from SMILES. -/
def methylCarbanion : Molecule := mol!"[CH3-]"

theorem methylCarbanion_valid : methylCarbanion.ValidMolecule := by decide
theorem methylCarbanion_formula : methylCarbanion.formula = "CH3" := by decide
theorem methylCarbanion_charge : methylCarbanion.netCharge = -1 := by decide

end SmilesExamples
end Orgchem
