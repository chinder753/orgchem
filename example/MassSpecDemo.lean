import Orgchem

namespace MassSpecDemo

open Orgchem
open Orgchem.Molecule
open Orgchem.MassSpec

def ethanol         : Molecule := mol!"CCO"
def pyridine        : Molecule := mol!"c1ccncc1"
def glycine         : Molecule := mol!"NCC(=O)O"
def urea            : Molecule := mol!"NC(=O)N"
def ethylenediamine : Molecule := mol!"NCCN"

-- Nominal monoisotopic masses verified by `decide`
theorem ethanol_mass         : ethanol.nominalMass = 46 := by decide
theorem pyridine_mass        : pyridine.nominalMass = 79 := by decide
theorem glycine_mass         : glycine.nominalMass = 75 := by decide
theorem urea_mass            : urea.nominalMass = 60 := by decide
theorem ethylenediamine_mass : ethylenediamine.nominalMass = 60 := by decide

-- Instantiations of the universal `nitrogen_rule`:
-- odd nominal mass <-> odd number of nitrogen atoms
theorem pyridine_nitrogen_rule :
    pyridine.nominalMass % 2 = pyridine.countElement .N % 2 :=
  nitrogen_rule pyridine (by chem_valid) (by decide)

theorem glycine_nitrogen_rule :
    glycine.nominalMass % 2 = glycine.countElement .N % 2 :=
  nitrogen_rule glycine (by chem_valid) (by decide)

theorem urea_nitrogen_rule :
    urea.nominalMass % 2 = urea.countElement .N % 2 :=
  nitrogen_rule urea (by chem_valid) (by decide)

end MassSpecDemo
