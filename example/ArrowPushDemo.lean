import Orgchem

namespace ArrowPushDemo

open Orgchem
open Orgchem.Molecule
open Orgchem.ArrowPush

/-- Formaldehyde (`C=O`, atom `0` = C, atom `1` = O). -/
def formaldehyde : Molecule := mol!"C=O"

/-- Step 1: Heterolytic π-bond cleavage (`C=O` → `C⁺-O⁻`) via `bondToLonePair`. -/
def polarizedFormaldehyde : Molecule :=
  match bondToLonePair formaldehyde 0 1 with
  | some m => m
  | none => formaldehyde

/-- Step 2: Reverse lone-pair donation (`C⁺-O⁻` → `C=O`) via `lonePairToBond`. -/
def reformedFormaldehyde : Molecule :=
  match lonePairToBond polarizedFormaldehyde 1 0 with
  | some m => m
  | none => polarizedFormaldehyde

theorem step1_valid : ArrowStep formaldehyde polarizedFormaldehyde := by
  apply ArrowStep.bondToLonePair 0 1
  decide

theorem step2_valid : ArrowStep polarizedFormaldehyde reformedFormaldehyde := by
  apply ArrowStep.lonePairToBond 1 0
  decide

/-- Two-step reversible mechanism `C=O → C⁺-O⁻ → C=O`. -/
theorem roundTrip_mechanism : Mechanism formaldehyde reformedFormaldehyde :=
  Mechanism.step step1_valid (Mechanism.step step2_valid (Mechanism.refl _))

-- Conservation properties derived directly from the general `Mechanism` theorems
example : reformedFormaldehyde.atoms.map (·.elem) = formaldehyde.atoms.map (·.elem) :=
  roundTrip_mechanism.preserves_elements

example : reformedFormaldehyde.netCharge = 0 := by
  rw [roundTrip_mechanism.preserves_netCharge]
  decide

example : reformedFormaldehyde.totalElectrons = formaldehyde.totalElectrons :=
  roundTrip_mechanism.preserves_totalElectrons

example : reformedFormaldehyde.ValidMolecule :=
  roundTrip_mechanism.preserves_valid (by chem_valid)

/-- Negative check: lone-pair attack onto a saturated methane carbon (violating octet) is rejected. -/
def methanePlusHydroxide : Molecule := mol!"C.[OH-]"

theorem octet_violation_rejected :
    lonePairToBond methanePlusHydroxide 1 0 = none := by decide

end ArrowPushDemo
