import Orgchem

namespace AromaticIHDDemo

open Orgchem
open Orgchem.Molecule
open Orgchem.Symmetry
open Orgchem.IHD

-- 1. Aromatic SMILES parsed & Kekulized at compile time
def benzene  : Molecule := mol!"c1ccccc1"
def pyridine : Molecule := mol!"c1ccncc1"
def phenol   : Molecule := mol!"c1ccc(O)cc1"
def pyrrole  : Molecule := mol!"[nH]1cccc1"
def toluene  : Molecule := mol!"Cc1ccccc1"
def alkyne   : Molecule := mol!"C#C"

theorem benzene_valid   : benzene.ValidMolecule := by chem_valid
theorem benzene_formula : benzene.formula = "C6H6" := by decide
theorem benzene_ihd     : benzene.ihd = 4 := by decide
theorem benzene_13c     : carbon13NMRSignals benzene = 1 := by decide

theorem pyridine_valid   : pyridine.ValidMolecule := by chem_valid
theorem pyridine_formula : pyridine.formula = "C5H5N" := by decide
theorem pyridine_ihd     : pyridine.ihd = 4 := by decide
-- Localized single-Kekule graph breaks mirror symmetry (5 carbons),
-- whereas resonance-averaged delocalized symmetry recovers the experimental 3 signals!
theorem pyridine_kekule_13c      : carbon13NMRSignals pyridine = 5 := by decide
theorem pyridine_delocalized_13c : delocalizedCarbon13NMRSignals pyridine = 3 := by decide

theorem phenol_valid           : phenol.ValidMolecule := by chem_valid
theorem phenol_formula         : phenol.formula = "C6H6O" := by decide
theorem phenol_ihd             : phenol.ihd = 4 := by decide
theorem phenol_acidic          : phenol.HasAcidicProton := by decide
theorem phenol_delocalized_13c : delocalizedCarbon13NMRSignals phenol = 4 := by decide

theorem pyrrole_valid           : pyrrole.ValidMolecule := by chem_valid
theorem pyrrole_formula         : pyrrole.formula = "C4H5N" := by decide
theorem pyrrole_ihd             : pyrrole.ihd = 3 := by decide
theorem pyrrole_delocalized_13c : delocalizedCarbon13NMRSignals pyrrole = 2 := by decide

theorem toluene_delocalized_13c : delocalizedCarbon13NMRSignals toluene = 5 := by decide
theorem benzene_delocalized_13c : delocalizedCarbon13NMRSignals benzene = 1 := by decide

theorem alkyne_ihd       : alkyne.ihd = 2 := by decide

-- 2. Instantiation of the graph-theoretic IHD theorem: 2*IHD = 2*(|E| - |V| + 1 + pi)
theorem benzene_ihd2_formula_eq_graph :
    benzene.ihd2 = 2 * ((benzene.bonds.length : Int) - (benzene.atoms.length : Int) + 1 + (benzene.piBondCount : Int)) :=
  ihd2_eq_twice_rings_plus_pi benzene (by decide) (by decide)

end AromaticIHDDemo
