import Orgchem

open Orgchem
open Orgchem.Molecule
open Orgchem.ArrowPush
open Orgchem.Smiles
open Orgchem.Pericyclic
open Orgchem.Redox
open Orgchem.QualitativeOrder
open Orgchem.QualitativeOrder.Carbocation
open Orgchem.Symmetry
open Orgchem.Stereochem
open Orgchem.ProtectingGroups
open Orgchem.Tactics
open Orgchem.IHD
open Orgchem.Baldwin
open Orgchem.CIP
open Orgchem.Retrosynthesis
open Orgchem.MassSpec
open Orgchem.Resonance
open Orgchem.Aromaticity
open Orgchem.Reactions.Grignard

/-! ### Compile-Time Proof Tests -/

-- 1. Molecule validity & invalid pentavalent carbon rejection
private def pentavalentCarbon : Molecule :=
  { atoms :=
      [ { elem := .C, lonePairs := 0, formalCharge := 0 }
      , { elem := .H, lonePairs := 0, formalCharge := 0 }
      , { elem := .H, lonePairs := 0, formalCharge := 0 }
      , { elem := .H, lonePairs := 0, formalCharge := 0 }
      , { elem := .H, lonePairs := 0, formalCharge := 0 }
      , { elem := .H, lonePairs := 0, formalCharge := 0 }
      ]
    bonds :=
      [ ⟨0, 1, .single⟩, ⟨0, 2, .single⟩, ⟨0, 3, .single⟩, ⟨0, 4, .single⟩, ⟨0, 5, .single⟩ ] }

example : ¬ pentavalentCarbon.ValidMolecule := by decide

-- 2. Acidic proton detection on SMILES-compiled molecules
example : (mol!"CCO").HasAcidicProton := by decide
example : (mol!"C#C").HasAcidicProton := by decide
example : (mol!"CN").HasAcidicProton := by decide
example : (mol!"CS").HasAcidicProton := by decide

example : ¬ (mol!"CCC").HasAcidicProton := by decide
example : ¬ (mol!"CC(=O)C").HasAcidicProton := by decide
example : ¬ (mol!"CC(=O)CCO[SiH3]").HasAcidicProton := by decide

-- 3. Arrow-pushing step and conservation theorems
example : ArrowStep grignardAttackReactants alkoxideIntermediate := grignardAttack_step
example : alkoxideIntermediate.ValidMolecule := grignardAttack_intermediate_valid
example : alkoxideIntermediate.netCharge = -1 := grignardAttack_preserves_charge
example : alkoxideIntermediate.totalElectrons = grignardAttackReactants.totalElectrons :=
  grignardAttack_preserves_electrons

-- 4. Pericyclic equivalence & selection rules
example : woodwardHoffmannAllowed 2 .thermal .conrotatory := by decide
example : dewarZimmermanAllowed 2 .thermal .conrotatory := by decide
example : woodwardHoffmannAllowed 3 .thermal .disrotatory := by decide
example : dewarZimmermanAllowed 3 .thermal .disrotatory := by decide
example : woodwardHoffmannAllowed 4 .photochemical .disrotatory := by decide
example : dewarZimmermanAllowed 4 .photochemical .disrotatory := by decide
example : cycloadditionAllowed 4 2 .thermal := by decide
example : ¬ cycloadditionAllowed 2 2 .thermal := by decide
example : cycloadditionAllowed 2 2 .photochemical := by decide

-- 5. Carbon oxidation states & redox-neutral unreachability
example : (mol!"C").carbonOxidationState = -4 := by decide
example : (mol!"CO").carbonOxidationState = -2 := by decide
example : (mol!"C=O").carbonOxidationState = 0 := by decide
example : (mol!"O=CO").carbonOxidationState = 2 := by decide
example : (mol!"O=C=O").carbonOxidationState = 4 := by decide
example : (mol!"CCO").carbonOxidationState = -4 := by decide
example : (mol!"CC=O").carbonOxidationState = -2 := by decide

example (Lib : List ReactionRule) (hNeutral : ∀ R ∈ Lib, RedoxNeutral R) :
    ¬ Reachable Lib (mol!"CCO") (mol!"CC=O") := by
  apply redoxNeutral_unreachable Lib hNeutral
  decide

-- 6. Qualitative carbocation poset comparisons & incomparability
example : primaryCation.lt tertiaryCation := by decide
example : secondaryCation.lt secondaryAllylicCation := by decide
example : Incomparable tertiaryCation primaryAllylicCation := by decide
example : compareCarbocations primaryCation tertiaryCation = .less := by decide
example : compareCarbocations tertiaryCation primaryAllylicCation = .incomparable := by decide

-- 7. ¹³C NMR symmetry equivalence & C5H10O ketone uniqueness
example : carbon13NMRSignals (mol!"CC(=O)C") = 2 := by decide
example : carbon13NMRSignals (mol!"CCC(=O)CC") = 3 := by decide
example : carbon13NMRSignals (mol!"CC(=O)C(C)C") = 4 := by decide
example : carbon13NMRSignals (mol!"CCCC(=O)C") = 5 := by decide
example : carbon13NMRSignals (mol!"O=C1CCCCC1") = 4 := by decide
example : carbon13NMRSignals (mol!"CC(=O)C(C)(C)C") = 4 := by decide

example :
    filterByCarbon13NMR
      [ ("3-pentanone", mol!"CCC(=O)CC")
      , ("3-methyl-2-butanone", mol!"CC(=O)C(C)C")
      , ("2-pentanone", mol!"CCCC(=O)C")
      ] 3 = ["3-pentanone"] := by decide

-- 8. Stereochemistry: S_4 permutation-parity SN2 Walden inversion, CIP rank-shift subtlety & double-inversion retention
example : cipConfig ligandPriority chiralCHBrClF = .R := chiralCHBrClF_is_R
example : cipConfig ligandPriority (backsideAttack chiralCHBrClF "I" 0) = .S :=
  single_sn2_iodide_inverts_to_S
example : cipConfig ligandPriority (backsideAttack chiralCHBrClF "SH" 0) = .R :=
  single_sn2_thiolate_retains_R_label
example :
    cipConfig ligandPriority (backsideAttack (backsideAttack chiralCHBrClF "N3" 0) "I" 0) = .R :=
  double_sn2_ngp_retains_R
example :
    cipConfig ligandPriority
      (iteratedBacksideAttack chiralCHBrClF [("N3", 0), ("OAc", 0), ("I", 0)]) = .S := by
  decide

-- 9. Tactics (`chem_valid`), total oxidation state = netCharge, & protecting-group orthogonality
example : (mol!"CC(=O)CCO").ValidMolecule := by chem_valid
example : (mol!"O=C1CCCCC1").totalOxidationState = (mol!"O=C1CCCCC1").netCharge :=
  totalOxidationState_eq_netCharge _ (by chem_valid)
example : (mol!"[CH3-]").totalOxidationState = -1 := by decide

example : reagentCompat .tbaf .bnEther = .compatible := tbaf_orthogonal_to_bnEther
example : reagentCompat .h2PdC .tbsEther = .compatible := h2PdC_orthogonal_to_tbsEther
example : reagentCompat .aqAcid .bnEther = .compatible := aqAcid_orthogonal_to_bnEther

private def testScaffold : SynthesisState :=
  [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]

example :
    auditRoute testScaffold
      [ { reagent := .tbsCl, targetSite := "C1", resultGroup := .tbsEther }
      , { reagent := .naBH4, targetSite := "C3", resultGroup := .hydroxyl }
      , { reagent := .bnBrNaH, targetSite := "C3", resultGroup := .bnEther }
      , { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }
      ] = .ok [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)] := by
  decide

example :
    (match auditRoute testScaffold [{ reagent := .meMgBr, targetSite := "C3", resultGroup := .hydroxyl }] with
     | .error _ => true
     | .ok _ => false) = true := by
  decide

-- 10. Aromatic SMILES Kekuléization, IHD, and Baldwin's ring-closure rules
example : (mol!"c1ccccc1").ValidMolecule := by chem_valid
example : (mol!"c1ccccc1").formula = "C6H6" := by decide
example : (mol!"c1ccccc1").ihd = 4 := by decide
example : carbon13NMRSignals (mol!"c1ccccc1") = 1 := by decide

example : (mol!"c1ccncc1").ValidMolecule := by chem_valid
example : (mol!"c1ccncc1").formula = "C5H5N" := by decide
example : (mol!"c1ccncc1").ihd = 4 := by decide
example : carbon13NMRSignals (mol!"c1ccncc1") = 5 := by decide

example : (mol!"c1ccc(O)cc1").ValidMolecule := by chem_valid
example : (mol!"c1ccc(O)cc1").formula = "C6H6O" := by decide
example : (mol!"c1ccc(O)cc1").HasAcidicProton := by decide

example : (mol!"[nH]1cccc1").ValidMolecule := by chem_valid
example : (mol!"[nH]1cccc1").formula = "C4H5N" := by decide
example : (mol!"[nH]1cccc1").ihd = 3 := by decide

example : BaldwinFavored 5 .exo .trig := by decide
example : ¬ BaldwinFavored 5 .endo .trig := by decide
example : BaldwinFavored 6 .endo .trig := by decide
example : BaldwinFavored 5 .exo .dig := by decide
example : ¬ BaldwinFavored 4 .exo .dig := by decide

-- 11. Delocalized aromatic ¹³C NMR symmetry & CIP priority / chirality detection
example : delocalizedCarbon13NMRSignals (mol!"c1ccccc1") = 1 := by decide
example : delocalizedCarbon13NMRSignals (mol!"c1ccncc1") = 3 := by decide
example : delocalizedCarbon13NMRSignals (mol!"c1ccc(O)cc1") = 4 := by decide
example : delocalizedCarbon13NMRSignals (mol!"[nH]1cccc1") = 2 := by decide
example : delocalizedCarbon13NMRSignals (mol!"Cc1ccccc1") = 5 := by decide
example : delocalizedCarbon13NMRSignals (mol!"C1=C[CH-]C=C1") = 1 := by decide
example : delocalizedCarbon13NMRSignals (mol!"C1=CC=C[CH+]C=C1") = 1 := by decide

example : findChiralCenters (mol!"C(Br)(Cl)F") = [0] := by decide
example : cipCompare (mol!"C(Br)(Cl)F") 0 1 2 = .gt := by decide
example : findChiralCenters (mol!"CC(O)c1ccccc1") = [1] := by decide
example (m : Molecule) (c a b : Nat) :
    cipCompare m c a b = (cipCompare m c b a).swap :=
  cipCompare_antisymm m c a b
example : findChiralCenters (mol!"O=CC(O)CO") = [2] := by decide
example : cipCompare (mol!"O=CC(O)CO") 2 1 4 = .gt := by decide
example : findChiralCenters (mol!"CCC(O)C") = [2] := by decide
example : findChiralCenters (mol!"CC(O)C") = [] := by decide

-- 12. SMILES `@`/`@@` + `/` `\` stereochemistry & certified synthesis planner
example : ((parseSmilesStereo "F/C=C/F").map (·.ezBonds)) = .ok [(1, 2, .E)] := by decide
example : ((parseSmilesStereo "F/C=C\\F").map (·.ezBonds)) = .ok [(1, 2, .Z)] := by decide
example : ((parseSmilesStereo "[C@H](Br)(Cl)F").map (·.chiralTags)) = .ok [(0, .ccw)] := by decide
example : ((parseSmilesStereo "[C@@H](Br)(Cl)F").map (·.chiralTags)) = .ok [(0, .cw)] := by decide
example : ((parseSmilesStereo "[C@H](Br)(Cl)F").map inferRSConfigs) = .ok [(0, .R)] := by decide
example : ((parseSmilesStereo "[C@@H](Br)(Cl)F").map inferRSConfigs) = .ok [(0, .S)] := by decide
example : ((parseSmilesStereo "Br[C@@H](Cl)F").map inferRSConfigs) = .ok [(1, .R)] := by decide
example : ((parseSmilesStereo "Br[C@H](Cl)F").map inferRSConfigs) = .ok [(1, .S)] := by decide
example : ((parseSmilesStereo "N[C@@H](C)C(=O)O").map inferRSConfigs) = .ok [(1, .S)] := by decide

example :
    (planSynthesisRoute
      [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]
      [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)] 5).map List.length = some 4 := by
  decide

-- 13. Trisubstituted CIP-driven E/Z, ArrowPush round-trip & negative cases
example : ((parseSmilesStereo "Cl/C(F)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .E)] := by decide
example : ((parseSmilesStereo "F/C(Cl)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .Z)] := by decide
example : (bondToLonePair (mol!"C=O") 0 1).isSome = true := by decide
example : lonePairToBond (mol!"C.[OH-]") 1 0 = none := by decide
example : planSynthesisRoute [("C1", .hydroxyl)] [("C1", .alkene)] 4 = none := by decide
example : (mol!"c1ccncc1").totalOxidationState = 0 := by decide
example : (mol!"[NH4+]").totalOxidationState = 1 := by decide

-- 14. Mass Spectrometry Nitrogen Rule, Resonance Equivalence & Step Commutativity
example : (mol!"CCO").nominalMass = 46 := by decide
example : (mol!"c1ccncc1").nominalMass = 79 := by decide
example : (mol!"NCC(=O)O").nominalMass = 75 := by decide
example : (mol!"NC(=O)N").nominalMass = 60 := by decide
example : (mol!"NCC(=O)O").nominalMass % 2 = (mol!"NCC(=O)O").countElement .N % 2 :=
  nitrogen_rule _ (by chem_valid) (by decide)
example : ResonanceEquiv formate1 formate2 := formate_resonance_equiv
private def deprotScaffold : SynthesisState :=
  [("C1", .tbsEther), ("C3", .bnEther), ("C5", .ester)]

example :
    auditRoute deprotScaffold
      [ { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }
      , { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl } ] =
    auditRoute deprotScaffold
      [ { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl }
      , { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl } ] := by
  decide

-- 15. Graph-level Hückel & Baird aromaticity classification
example : classifyAromaticity (mol!"c1ccccc1") = .aromatic := by decide
example : classifyAromaticity (mol!"c1ccncc1") = .aromatic := by decide
example : classifyAromaticity (mol!"[nH]1cccc1") = .aromatic := by decide
example : classifyAromaticity (mol!"C1=C[CH-]C=C1") = .aromatic := by decide
example : classifyAromaticity (mol!"C1=CC=C[CH+]C=C1") = .aromatic := by decide
example : classifyAromaticity (mol!"C1=CC=C1") = .antiaromatic := by decide
example : classifyBairdAromaticity (mol!"C1=CC=C1") = .aromatic := by decide
example : classifyAromaticity (mol!"C1=CCC=C1") = .nonAromatic := by decide
example : (mol!"c1ccc2ccccc2c1").ValidMolecule := by chem_valid
example : classifyAromaticity (mol!"c1ccc2ccccc2c1") = .aromatic := by decide
example : delocalizedCarbon13NMRSignals (mol!"c1ccc2ccccc2c1") = 3 := by decide
example : classifyAromaticity (mol!"c1ccc2[nH]ccc2c1") = .aromatic := by decide

/-! ### Runtime Test Runner -/

private def runCheck (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"  [PASS] {name}"
    return true
  else
    IO.println s!"  [FAIL] {name}"
    return false

private def isError {α ε : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def isOkValid (s : String) (expectedFormula : String) : Bool :=
  match parseSmiles s with
  | .ok m => decide m.ValidMolecule && m.formula == expectedFormula
  | .error _ => false

def main : IO UInt32 := do
  IO.println "=== Running Orgchem Test Suite ==="
  let results ← [
    runCheck "Valid SMILES: CCO -> C2H6O" (isOkValid "CCO" "C2H6O"),
    runCheck "Valid SMILES: CC(=O)CCO -> C4H8O2" (isOkValid "CC(=O)CCO" "C4H8O2"),
    runCheck "Valid SMILES: O=C1CCCCC1 -> C6H10O" (isOkValid "O=C1CCCCC1" "C6H10O"),
    runCheck "Valid SMILES: [CH3-] -> CH3" (isOkValid "[CH3-]" "CH3"),
    runCheck "Valid SMILES: CC(=O)CCO[SiH3] -> C4H10O2Si" (isOkValid "CC(=O)CCO[SiH3]" "C4H10O2Si"),
    runCheck "Reject invalid element: X" (isError (parseSmiles "X")),
    runCheck "Reject unclosed branch: C(C" (isError (parseSmiles "C(C")),
    runCheck "Reject unclosed ring: C1CC" (isError (parseSmiles "C1CC")),
    runCheck "Reject pentavalent carbon: C(C)(C)(C)(C)C" (isError (parseSmiles "C(C)(C)(C)(C)C")),
    runCheck "Grignard rejects unprotected hydroxyketone"
      (checkGrignardCompatibility hydroxyKetone != .compatible),
    runCheck "Grignard accepts silyl-protected ketone"
      (checkGrignardCompatibility protectedKetone == .compatible),
    runCheck "Target diol formula is C5H12O2" (targetDiol.formula == "C5H12O2"),
    runCheck "Alkoxide intermediate valid & charge -1"
      (decide alkoxideIntermediate.ValidMolecule && alkoxideIntermediate.netCharge == -1),
    runCheck "Carbon OS: CH4 = -4, CH3OH = -2, CH2O = 0, HCOOH = +2, CO2 = +4"
      ((mol!"C").carbonOxidationState == -4 &&
       (mol!"CO").carbonOxidationState == -2 &&
       (mol!"C=O").carbonOxidationState == 0 &&
       (mol!"O=CO").carbonOxidationState == 2 &&
       (mol!"O=C=O").carbonOxidationState == 4),
    runCheck "Carbon OS: ethanol (-4) != acetaldehyde (-2)"
      ((mol!"CCO").carbonOxidationState == -4 && (mol!"CC=O").carbonOxidationState == -2),
    runCheck "Poset: primary < tertiary"
      (compareCarbocations primaryCation tertiaryCation == .less),
    runCheck "Poset: tertiary vs primary allylic = incomparable"
      (compareCarbocations tertiaryCation primaryAllylicCation == .incomparable),
    runCheck "13C NMR signals: acetone=2, 3-pentanone=3, cyclohexanone=4, pinacolone=4"
      (carbon13NMRSignals (mol!"CC(=O)C") == 2 &&
       carbon13NMRSignals (mol!"CCC(=O)CC") == 3 &&
       carbon13NMRSignals (mol!"O=C1CCCCC1") == 4 &&
       carbon13NMRSignals (mol!"CC(=O)C(C)(C)C") == 4),
    runCheck "C5H10O ketone with 3 13C NMR signals uniquely identifies 3-pentanone"
      (filterByCarbon13NMR
        [("3-pentanone", mol!"CCC(=O)CC"), ("3-methyl-2-butanone", mol!"CC(=O)C(C)C"), ("2-pentanone", mol!"CCCC(=O)C")]
        3 == ["3-pentanone"]),
    runCheck "Stereochem (S4 parity): I- inverts R->S, SH- retains R label, NGP double SN2 retains R"
      (cipConfig ligandPriority (backsideAttack chiralCHBrClF "I" 0) == .S &&
       cipConfig ligandPriority (backsideAttack chiralCHBrClF "SH" 0) == .R &&
       cipConfig ligandPriority (backsideAttack (backsideAttack chiralCHBrClF "N3" 0) "I" 0) == .R),
    runCheck "Diagnostics: empty on valid molecule, non-empty on pentavalent carbon"
      ((diagnoseInvalidMolecule (mol!"CCO")).isEmpty &&
       !(diagnoseInvalidMolecule pentavalentCarbon).isEmpty),
    runCheck "Total oxidation state equals net charge on [CH3-] and ethanol"
      ((mol!"[CH3-]").totalOxidationState == (mol!"[CH3-]").netCharge &&
       (mol!"CCO").totalOxidationState == (mol!"CCO").netCharge),
    runCheck "Protecting groups: direct MeMgBr rejected, 4-step orthogonal route succeeds"
      (isError (auditRoute testScaffold [{ reagent := .meMgBr, targetSite := "C3", resultGroup := .hydroxyl }]) &&
       auditRoute testScaffold
         [ { reagent := .tbsCl, targetSite := "C1", resultGroup := .tbsEther }
         , { reagent := .naBH4, targetSite := "C3", resultGroup := .hydroxyl }
         , { reagent := .bnBrNaH, targetSite := "C3", resultGroup := .bnEther }
         , { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }
         ] == .ok [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)]),
    runCheck "Aromatic SMILES: benzene (C6H6, IHD=4, 1 signal) & pyridine (C5H5N, IHD=4, 5 Kekulé carbons)"
      (isOkValid "c1ccccc1" "C6H6" && (mol!"c1ccccc1").ihd == 4 && carbon13NMRSignals (mol!"c1ccccc1") == 1 &&
       isOkValid "c1ccncc1" "C5H5N" && (mol!"c1ccncc1").ihd == 4 && carbon13NMRSignals (mol!"c1ccncc1") == 5),
    runCheck "Aromatic SMILES: phenol (C6H6O, acidic) & pyrrole ([nH]1cccc1 -> C4H5N, IHD=3)"
      (isOkValid "c1ccc(O)cc1" "C6H6O" && decide (mol!"c1ccc(O)cc1").HasAcidicProton &&
       isOkValid "[nH]1cccc1" "C4H5N" && (mol!"[nH]1cccc1").ihd == 3),
    runCheck "Baldwin rules: 5-exo-trig=true, 5-endo-trig=false, 6-endo-trig=true, 5-exo-dig=true"
      (baldwinFavored 5 .exo .trig && !baldwinFavored 5 .endo .trig &&
       baldwinFavored 6 .endo .trig && baldwinFavored 5 .exo .dig),
    runCheck "Delocalized 13C NMR: benzene=1, pyridine=3, phenol=4, pyrrole=2, toluene=5, Cp-=1, tropylium=1"
      (delocalizedCarbon13NMRSignals (mol!"c1ccccc1") == 1 &&
       delocalizedCarbon13NMRSignals (mol!"c1ccncc1") == 3 &&
       delocalizedCarbon13NMRSignals (mol!"c1ccc(O)cc1") == 4 &&
       delocalizedCarbon13NMRSignals (mol!"[nH]1cccc1") == 2 &&
       delocalizedCarbon13NMRSignals (mol!"Cc1ccccc1") == 5 &&
       delocalizedCarbon13NMRSignals (mol!"C1=C[CH-]C=C1") == 1 &&
       delocalizedCarbon13NMRSignals (mol!"C1=CC=C[CH+]C=C1") == 1),
    runCheck "CIP chirality: CHBrClF=[0], glyceraldehyde=[2], 2-butanol=[2], 1-phenylethanol=[1], 2-propanol=[]"
      (findChiralCenters (mol!"C(Br)(Cl)F") == [0] &&
       findChiralCenters (mol!"O=CC(O)CO") == [2] &&
       cipCompare (mol!"O=CC(O)CO") 2 1 4 == .gt &&
       findChiralCenters (mol!"CCC(O)C") == [2] &&
       findChiralCenters (mol!"CC(O)c1ccccc1") == [1] &&
       findChiralCenters (mol!"CC(O)C") == []),
    runCheck "SMILES stereo & CIP->R/S: [C@H](Br)(Cl)F=R, Br[C@@H](Cl)F=R, L-alanine=S"
      (((parseSmilesStereo "F/C=C/F").map (·.ezBonds)) == .ok [(1, 2, .E)] &&
       ((parseSmilesStereo "F/C=C\\F").map (·.ezBonds)) == .ok [(1, 2, .Z)] &&
       ((parseSmilesStereo "[C@H](Br)(Cl)F").map inferRSConfigs) == .ok [(0, .R)] &&
       ((parseSmilesStereo "[C@@H](Br)(Cl)F").map inferRSConfigs) == .ok [(0, .S)] &&
       ((parseSmilesStereo "Br[C@@H](Cl)F").map inferRSConfigs) == .ok [(1, .R)] &&
       ((parseSmilesStereo "N[C@@H](C)C(=O)O").map inferRSConfigs) == .ok [(1, .S)]),
    runCheck "Retrosynthesis BFS: automatically finds 4-step orthogonal route"
      (match planSynthesisRoute
          [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]
          [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)] 5 with
       | some steps =>
         steps.length == 4 &&
         auditRoute [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)] steps ==
           .ok [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)]
       | none => false),
    runCheck "Trisubstituted CIP-driven E/Z: Cl/C(F)=C/Br -> E, F/C(Cl)=C/Br -> Z"
      (((parseSmilesStereo "Cl/C(F)=C/Br").map (·.ezBonds)) == .ok [(1, 3, .E)] &&
       ((parseSmilesStereo "F/C(Cl)=C/Br").map (·.ezBonds)) == .ok [(1, 3, .Z)]),
    runCheck "ArrowPush round-trip on C=O & reject saturated C attack"
      ((match bondToLonePair (mol!"C=O") 0 1 with
        | some zw =>
          decide zw.ValidMolecule &&
          (match lonePairToBond zw 1 0 with
           | some rev => decide rev.ValidMolecule && rev.netCharge == 0
           | none => false)
        | none => false) &&
       (lonePairToBond (mol!"C.[OH-]") 1 0 == none)),
    runCheck "Retrosynthesis negative: unreachable hydroxyl -> alkene returns none"
      (planSynthesisRoute [("C1", .hydroxyl)] [("C1", .alkene)] 4 == none),
    runCheck "Total oxidation state equals net charge on pyridine (0) and [NH4+] (+1)"
      ((mol!"c1ccncc1").totalOxidationState == 0 && (mol!"[NH4+]").totalOxidationState == 1),
    runCheck "Nitrogen Rule: glycine=75 (1 N), pyridine=79 (1 N), urea=60 (2 N), ethanol=46 (0 N)"
      ((mol!"NCC(=O)O").nominalMass == 75 && (mol!"c1ccncc1").nominalMass == 79 &&
       (mol!"NC(=O)N").nominalMass == 60 && (mol!"CCO").nominalMass == 46),
    runCheck "Resonance & commutativity: formate2 valid q=-1, TBAF/H2PdC orthogonal steps commute"
      (decide formate2.ValidMolecule && formate2.netCharge == -1 &&
       decide (SameSigmaSkeleton formate1 formate2) &&
       auditRoute deprotScaffold
         [ { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }
         , { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl } ] ==
       auditRoute deprotScaffold
         [ { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl }
         , { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl } ]),
    runCheck "Hückel/Baird & fused aromaticity: benzene/Cp-/tropylium/naphthalene(3 NMR)/indole=aromatic, CBD=anti/Baird-arom"
      (classifyAromaticity (mol!"c1ccccc1") == .aromatic &&
       classifyAromaticity (mol!"c1ccncc1") == .aromatic &&
       classifyAromaticity (mol!"[nH]1cccc1") == .aromatic &&
       classifyAromaticity (mol!"C1=C[CH-]C=C1") == .aromatic &&
       classifyAromaticity (mol!"C1=CC=C[CH+]C=C1") == .aromatic &&
       classifyAromaticity (mol!"c1ccc2ccccc2c1") == .aromatic &&
       delocalizedCarbon13NMRSignals (mol!"c1ccc2ccccc2c1") == 3 &&
       classifyAromaticity (mol!"c1ccc2[nH]ccc2c1") == .aromatic &&
       classifyAromaticity (mol!"C1=CC=C1") == .antiaromatic &&
       classifyBairdAromaticity (mol!"C1=CC=C1") == .aromatic &&
       classifyAromaticity (mol!"C1=CCC=C1") == .nonAromatic)
  ].mapM id
  let passed := (results.filter id).length
  let total := results.length
  IO.println s!"Summary: {passed}/{total} checks passed."
  return if passed == total then 0 else 1
