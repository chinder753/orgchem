import Orgchem

namespace ProtectingGroupsDemo

open Orgchem.ProtectingGroups

/-- Polyfunctional scaffold containing a free hydroxyl, ketone, and ester. -/
def scaffold : SynthesisState :=
  [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]

/-- Bad route: directly applying Grignard `meMgBr` on `"C3"` fails due to free `-OH` at `"C1"` and ester at `"C5"`. -/
def badDirectGrignard : List SynthesisStep :=
  [{ reagent := .meMgBr, targetSite := "C3", resultGroup := .hydroxyl }]

theorem bad_route_rejected :
    auditRoute scaffold badDirectGrignard =
      .error (.offTargetSideReaction 1 "C1" .hydroxyl "acidic proton quenches Grignard") := by
  decide

/-- Orthogonal 4-step route:
1. Protect C1 `-OH` as `-OTBS` (`tbsCl`)
2. Chemoselectively reduce C3 ketone over C5 ester (`naBH4`)
3. Benzylate C3 `-OH` (`bnBrNaH`)
4. Orthogonally cleave C1 `-OTBS` with fluoride (`tbaf`, leaving C3 `-OBn` and C5 ester intact). -/
def orthogonalRoute : List SynthesisStep :=
  [ { reagent := .tbsCl, targetSite := "C1", resultGroup := .tbsEther }
  , { reagent := .naBH4, targetSite := "C3", resultGroup := .hydroxyl }
  , { reagent := .bnBrNaH, targetSite := "C3", resultGroup := .bnEther }
  , { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }
  ]

theorem orthogonal_route_verified :
    auditRoute scaffold orthogonalRoute =
      .ok [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)] := by
  decide

end ProtectingGroupsDemo
