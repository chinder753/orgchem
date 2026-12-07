import Orgchem

namespace RedoxDemo

open Orgchem
open Orgchem.Redox

def methane      : Molecule := mol!"C"
def methanol     : Molecule := mol!"CO"
def formaldehyde : Molecule := mol!"C=O"
def formicAcid   : Molecule := mol!"O=CO"
def co2          : Molecule := mol!"O=C=O"

def ethanol     : Molecule := mol!"CCO"
def acetaldehyde : Molecule := mol!"CC=O"
def aceticAcid  : Molecule := mol!"CC(=O)O"

-- Formal verification of classic organic carbon oxidation states
theorem methane_ox      : methane.carbonOxidationState = -4 := by decide
theorem methanol_ox     : methanol.carbonOxidationState = -2 := by decide
theorem formaldehyde_ox : formaldehyde.carbonOxidationState = 0 := by decide
theorem formicAcid_ox   : formicAcid.carbonOxidationState = 2 := by decide
theorem co2_ox          : co2.carbonOxidationState = 4 := by decide

theorem ethanol_ox      : ethanol.carbonOxidationState = -4 := by decide
theorem acetaldehyde_ox : acetaldehyde.carbonOxidationState = -2 := by decide
theorem aceticAcid_ox   : aceticAcid.carbonOxidationState = 0 := by decide

/-- **Impossibility Proof**:
No finite sequence of redox-neutral reactions (e.g. acid-base, hydration/dehydration,
or functional group interconversion without external oxidant) can ever convert ethanol to acetaldehyde. -/
theorem ethanol_to_acetaldehyde_impossible_redox_neutral
    (Lib : List ReactionRule)
    (hNeutral : ∀ R ∈ Lib, RedoxNeutral R) :
    ¬ Reachable Lib ethanol acetaldehyde := by
  apply redoxNeutral_unreachable Lib hNeutral
  decide

end RedoxDemo
