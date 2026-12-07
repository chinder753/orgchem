import Orgchem

namespace RetrosynthesisDemo

open Orgchem
open Orgchem.Smiles
open Orgchem.Stereochem
open Orgchem.ProtectingGroups
open Orgchem.Retrosynthesis

-- 1. SMILES stereochemistry parsing (`@`/`@@` and `/`/`\`)
def transDifluoroethene : Except String StereoMolecule := parseSmilesStereo "F/C=C/F"
def cisDifluoroethene   : Except String StereoMolecule := parseSmilesStereo "F/C=C\\F"
def chiralHaloalkane    : Except String StereoMolecule := parseSmilesStereo "[C@H](Br)(Cl)F"

theorem trans_ez_verified :
    (transDifluoroethene.map (·.ezBonds)) = .ok [(1, 2, .E)] := by decide

theorem cis_ez_verified :
    (cisDifluoroethene.map (·.ezBonds)) = .ok [(1, 2, .Z)] := by decide

theorem chiral_tag_verified :
    (chiralHaloalkane.map (·.chiralTags)) = .ok [(0, .ccw)] := by decide

-- 2. Automatic certified 4-step orthogonal synthesis planning
def startScaffold : SynthesisState :=
  [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]

def goalScaffold : SynthesisState :=
  [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)]

def plannedRoute? : Option (List SynthesisStep) :=
  planSynthesisRoute startScaffold goalScaffold 5

theorem planned_route_found :
    plannedRoute?.isSome = true ∧ (plannedRoute?.map List.length) = some 4 := by decide

/-- Any route produced by `planSynthesisRoute` comes with a formal proof that `auditRoute` succeeds. -/
theorem planned_route_certified (steps : List SynthesisStep) (h : plannedRoute? = some steps) :
    auditRoute startScaffold steps = .ok goalScaffold :=
  planSynthesisRoute_sound h

end RetrosynthesisDemo
