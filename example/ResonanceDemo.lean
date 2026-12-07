import Orgchem

namespace ResonanceDemo

open Orgchem
open Orgchem.Resonance
open Orgchem.ProtectingGroups

-- 1. Formate anion resonance equivalence (`[O-]C=O` <-> `O=C[O-]`)
example : ResonanceEquiv formate1 formate2 := formate_resonance_equiv

example : formate2.netCharge = -1 := by
  rw [formate_resonance_equiv.preserves_netCharge]
  decide

example : formate2.totalElectrons = formate1.totalElectrons :=
  formate_resonance_equiv.preserves_totalElectrons

example : SameSigmaSkeleton formate1 formate2 :=
  formate_resonance_equiv.preserves_sigmaSkeleton

-- 2. Orthogonal deprotection step commutativity (Confluence):
-- Cleaving C1 `-OTBS` (`TBAF`) and C3 `-OBn` (`H2/Pd-C`) are strictly orthogonal,
-- so the two deprotection steps commute!
def protectedScaffold : SynthesisState :=
  [("C1", .tbsEther), ("C3", .bnEther), ("C5", .ester)]

def deprotectC1 : SynthesisStep :=
  { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }

def deprotectC3 : SynthesisStep :=
  { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl }

theorem orthogonal_deprotections_commute :
    auditRoute protectedScaffold [deprotectC1, deprotectC3] =
    auditRoute protectedScaffold [deprotectC3, deprotectC1] := by
  decide

-- In contrast, `TBSCl` on C1 and `NaBH4` on C3 do NOT commute:
-- reducing C3 first creates a second `-OH` that collides with `TBSCl`!
def ketoneScaffold : SynthesisState :=
  [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]

theorem protect_then_reduce_valid :
    auditRoute ketoneScaffold
      [ { reagent := .tbsCl, targetSite := "C1", resultGroup := .tbsEther }
      , { reagent := .naBH4, targetSite := "C3", resultGroup := .hydroxyl } ] =
    .ok [("C1", .tbsEther), ("C3", .hydroxyl), ("C5", .ester)] := by
  decide

theorem reduce_then_protect_conflicts :
    (match auditRoute ketoneScaffold
        [ { reagent := .naBH4, targetSite := "C3", resultGroup := .hydroxyl }
        , { reagent := .tbsCl, targetSite := "C1", resultGroup := .tbsEther } ] with
     | .error (.chemoselectivityConflict 2 .tbsCl "C3" .hydroxyl) => true
     | _ => false) = true := by
  decide

end ResonanceDemo
