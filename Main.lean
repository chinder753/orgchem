import Orgchem

open Orgchem
open Orgchem.Reactions.Grignard
open Orgchem.Smiles
open Orgchem.SmilesExamples
open Orgchem.Pericyclic
open Orgchem.QualitativeOrder
open Orgchem.QualitativeOrder.Carbocation
open Orgchem.Symmetry
open Orgchem.Stereochem
open Orgchem.ProtectingGroups
open Orgchem.IHD
open Orgchem.Baldwin
open Orgchem.CIP
open Orgchem.Retrosynthesis
open Orgchem.MassSpec
open Orgchem.Resonance
open Orgchem.Aromaticity
open Orgchem.Tactics

def showCheck (label : String) (m : Molecule) : IO Unit := do
  IO.println s!"[{label}]"
  IO.println s!"  Formula          : {m.formula}"
  IO.println s!"  Atoms / Bonds    : {m.atoms.length} atoms, {m.bonds.length} bonds"
  IO.println s!"  Valence Electrons: {m.totalElectrons} (net charge = {m.netCharge})"
  IO.println s!"  ValidMolecule    : {decide m.ValidMolecule}"
  match checkGrignardCompatibility m with
  | .compatible =>
    IO.println "  Grignard Check   : COMPATIBLE (no acidic protons)"
  | .rejected _ msg =>
    IO.println s!"  Grignard Check   : REJECTED"
    IO.println s!"    {msg}"

def showElectrocyclic (name : String) (n : Nat) : IO Unit := do
  let thCon := decide (woodwardHoffmannAllowed n .thermal .conrotatory)
  let thDis := decide (woodwardHoffmannAllowed n .thermal .disrotatory)
  let hvCon := decide (woodwardHoffmannAllowed n .photochemical .conrotatory)
  let hvDis := decide (woodwardHoffmannAllowed n .photochemical .disrotatory)
  let thMode := if thCon then "conrotatory (Mobius TS)" else if thDis then "disrotatory (Huckel TS)" else "none"
  let hvMode := if hvCon then "conrotatory (Mobius TS)" else if hvDis then "disrotatory (Huckel TS)" else "none"
  IO.println s!"  {name} ({2 * n} pi e-): thermal -> {thMode} | hν -> {hvMode}"

def runFullDemo : IO UInt32 := do
  IO.println "=== Formal Organic Chemistry Kernel (Pure Lean 4 MVP) ==="
  IO.println ""
  showCheck "Substrate: 4-hydroxybutan-2-one" hydroxyKetone
  IO.println ""
  showCheck "Step 1 (Silyl Protection): protected ketone" protectedKetone
  IO.println ""
  IO.println "[Step 2a (Arrow-Pushing Mechanism): Me- nucleophilic attack on C=O]"
  IO.println s!"  Reactants        : {grignardAttackReactants.formula}, e- = {grignardAttackReactants.totalElectrons}, q = {grignardAttackReactants.netCharge}"
  IO.println s!"  Alkoxide Product : {alkoxideIntermediate.formula}, e- = {alkoxideIntermediate.totalElectrons}, q = {alkoxideIntermediate.netCharge}"
  IO.println s!"  ArrowStep valid  : {decide alkoxideIntermediate.ValidMolecule}"
  IO.println ""
  showCheck "Step 2b (Grignard + Workup): protected tertiary alcohol" protectedTertiaryAlcohol
  IO.println ""
  showCheck "Step 3 (Deprotection): 3-methylbutane-1,3-diol" targetDiol
  IO.println ""
  IO.println "=== Compile-Time SMILES Macro (`mol!\"...\"`) Demo ==="
  IO.println ""
  showCheck "mol!\"CCO\" (ethanol)" ethanol
  IO.println ""
  showCheck "mol!\"CC(=O)CCO\" (4-hydroxybutan-2-one)" hydroxyKetoneSmiles
  IO.println ""
  showCheck "mol!\"CC(=O)CCO[SiH3]\" (silyl-protected ketone)" protectedKetoneSmiles
  IO.println ""
  showCheck "mol!\"O=C1CCCCC1\" (cyclohexanone)" cyclohexanone
  IO.println ""
  showCheck "mol!\"[CH3-]\" (methyl carbanion)" methylCarbanion
  IO.println ""
  IO.println "=== Pericyclic Equivalence: Woodward-Hoffmann <-> Dewar-Zimmerman ==="
  showElectrocyclic "Butadiene" 2
  showElectrocyclic "Hexatriene" 3
  showElectrocyclic "Octatetraene" 4
  IO.println s!"  Diels-Alder [4+2] thermal allowed : {decide (cycloadditionAllowed 4 2 .thermal)}"
  IO.println s!"  [2+2] cycloaddition thermal/hν    : thermal={decide (cycloadditionAllowed 2 2 .thermal)}, hν={decide (cycloadditionAllowed 2 2 .photochemical)}"
  IO.println ""
  IO.println "=== Redox Invariants & Qualitative Poset Reasoning ==="
  IO.println s!"  Carbon OS progression : CH4={(mol!"C").carbonOxidationState}, CH3OH={(mol!"CO").carbonOxidationState}, CH2O={(mol!"C=O").carbonOxidationState}, HCOOH={(mol!"O=CO").carbonOxidationState}, CO2={(mol!"O=C=O").carbonOxidationState}"
  IO.println s!"  Ethanol vs Acetaldehyde : {(mol!"CCO").carbonOxidationState} -> {(mol!"CC=O").carbonOxidationState} (unreachable via redox-neutral steps)"
  IO.println s!"  Carbocation poset (1° vs 3°)        : {reprStr (compareCarbocations primaryCation tertiaryCation)}"
  IO.println s!"  Carbocation poset (3° vs 1° allylic): {reprStr (compareCarbocations tertiaryCation primaryAllylicCation)}"
  IO.println ""
  IO.println "=== Molecular Symmetry (13C NMR) & SN2 Stereochemistry ==="
  let acetoneSig := carbon13NMRSignals (mol!"CC(=O)C")
  let pentanone3Sig := carbon13NMRSignals (mol!"CCC(=O)CC")
  let cyclohexanoneSig := carbon13NMRSignals (mol!"O=C1CCCCC1")
  let pinacoloneSig := carbon13NMRSignals (mol!"CC(=O)C(C)(C)C")
  IO.println s!"  13C NMR signals: acetone={acetoneSig}, 3-pentanone={pentanone3Sig}, cyclohexanone={cyclohexanoneSig}, pinacolone={pinacoloneSig}"
  let c5Matches := filterByCarbon13NMR [("3-pentanone", mol!"CCC(=O)CC"), ("3-methyl-2-butanone", mol!"CC(=O)C(C)C"), ("2-pentanone", mol!"CCCC(=O)C")] 3
  IO.println s!"  C5H10O ketone with 3 signals        : {reprStr c5Matches}"
  let sn2Iodide := cipConfig ligandPriority (backsideAttack chiralCHBrClF "I" 0)
  let sn2Thiolate := cipConfig ligandPriority (backsideAttack chiralCHBrClF "SH" 0)
  let sn2Twice := cipConfig ligandPriority (backsideAttack (backsideAttack chiralCHBrClF "N3" 0) "I" 0)
  IO.println s!"  SN2 on (R)-CHBrClF: +I- -> {reprStr sn2Iodide}, +SH- -> {reprStr sn2Thiolate} (CIP rank shifts!), +N3-/I- -> {reprStr sn2Twice}"
  IO.println ""
  IO.println "=== Protecting-Group Orthogonality & Synthesis Route Audit ==="
  let scaffold : SynthesisState := [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]
  let badRoute := [{ reagent := Reagent.meMgBr, targetSite := "C3", resultGroup := FunctionalGroup.hydroxyl }]
  let goodRoute :=
    [ { reagent := Reagent.tbsCl, targetSite := "C1", resultGroup := FunctionalGroup.tbsEther }
    , { reagent := Reagent.naBH4, targetSite := "C3", resultGroup := FunctionalGroup.hydroxyl }
    , { reagent := Reagent.bnBrNaH, targetSite := "C3", resultGroup := FunctionalGroup.bnEther }
    , { reagent := Reagent.tbaf, targetSite := "C1", resultGroup := FunctionalGroup.hydroxyl }
    ]
  IO.println s!"  Direct MeMgBr audit : {reprStr (auditRoute scaffold badRoute)}"
  IO.println s!"  Orthogonal 4-step   : {reprStr (auditRoute scaffold goodRoute)}"
  IO.println ""
  IO.println "=== Aromatic SMILES, Unsaturation (IHD), & Baldwin Rules ==="
  let benz := mol!"c1ccccc1"
  let pyr := mol!"c1ccncc1"
  let phen := mol!"c1ccc(O)cc1"
  IO.println s!"  Benzene  (c1ccccc1)   : {benz.formula}, IHD={benz.ihd}, 13C(deloc)={delocalizedCarbon13NMRSignals benz}"
  IO.println s!"  Pyridine (c1ccncc1)   : {pyr.formula}, IHD={pyr.ihd}, 13C(Kekule)={carbon13NMRSignals pyr}, 13C(deloc)={delocalizedCarbon13NMRSignals pyr}"
  IO.println s!"  Phenol   (c1ccc(O)cc1): {phen.formula}, IHD={phen.ihd}, 13C(deloc)={delocalizedCarbon13NMRSignals phen}, acidic={decide phen.HasAcidicProton}"
  IO.println s!"  Baldwin cyclizations  : 5-exo-trig={baldwinFavored 5 .exo .trig}, 5-endo-trig={baldwinFavored 5 .endo .trig}, 6-endo-trig={baldwinFavored 6 .endo .trig}, 5-exo-dig={baldwinFavored 5 .exo .dig}"
  IO.println ""
  IO.println "=== CIP Priority & Stereocenter Detection ==="
  let glyc := mol!"O=CC(O)CO"
  let but2 := mol!"CCC(O)C"
  let prop2 := mol!"CC(O)C"
  IO.println s!"  Glyceraldehyde (O=CC(O)CO) chiral centers : {reprStr (findChiralCenters glyc)}, -CHO vs -CH2OH = {reprStr (cipCompare glyc 2 1 4)}"
  IO.println s!"  2-Butanol vs 2-Propanol chiral centers    : {reprStr (findChiralCenters but2)} vs {reprStr (findChiralCenters prop2)}"
  IO.println ""
  IO.println "=== SMILES Stereochemistry & Certified Synthesis Planner ==="
  let transEZ := (parseSmilesStereo "F/C=C/F").map (·.ezBonds)
  let cisEZ := (parseSmilesStereo "F/C=C\\F").map (·.ezBonds)
  let planned := planSynthesisRoute [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]
    [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)] 5
  IO.println s!"  SMILES E/Z (F/C=C/F vs F/C=C\\F)       : {reprStr transEZ} vs {reprStr cisEZ}"
  IO.println s!"  BFS planned route steps count         : {reprStr (planned.map List.length)}"
  IO.println ""
  IO.println "=== Mass Spec Nitrogen Rule & Resonance Equivalence ==="
  let glyc := mol!"NCC(=O)O"
  let urea := mol!"NC(=O)N"
  IO.println s!"  Nominal mass (glycine vs urea)        : {glyc.nominalMass} (1 N, odd) vs {urea.nominalMass} (2 N, even)"
  IO.println s!"  Formate resonance preserves q / e-    : q={formate2.netCharge}, e-={formate2.totalElectrons}"
  IO.println ""
  IO.println "=== Graph-Level Hückel & Baird Aromaticity ==="
  IO.println s!"  Benzene / Pyridine / Tropylium        : {reprStr (classifyAromaticity (mol!"c1ccccc1"))} / {reprStr (classifyAromaticity (mol!"c1ccncc1"))} / {reprStr (classifyAromaticity (mol!"C1=CC=C[CH+]C=C1"))}"
  IO.println s!"  Cyclobutadiene (Hückel vs Baird)      : {reprStr (classifyAromaticity (mol!"C1=CC=C1"))} vs {reprStr (classifyBairdAromaticity (mol!"C1=CC=C1"))}"
  return 0

private def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | _    => acc.push c) ""

private def ezToJson (e : Nat × Nat × EZConfig) : String :=
  let (u, v, cfg) := e
  let cfgStr := match cfg with | .E => "E" | .Z => "Z"
  "{\"u\":" ++ toString u ++ ",\"v\":" ++ toString v ++ ",\"config\":\"" ++ cfgStr ++ "\"}"

private def chiralTagToJson (t : Nat × ChiralTag) : String :=
  let (idx, tag) := t
  let tagStr := match tag with | .ccw => "@" | .cw => "@@"
  "{\"atom\":" ++ toString idx ++ ",\"tag\":\"" ++ tagStr ++ "\"}"

private def rsToJson (r : Nat × Orientation) : String :=
  let (idx, ori) := r
  let oriStr := match ori with | .R => "R" | .S => "S"
  "{\"atom\":" ++ toString idx ++ ",\"config\":\"" ++ oriStr ++ "\"}"

private def aromToStr : AromaticityClass → String
  | .aromatic     => "aromatic"
  | .antiaromatic => "antiaromatic"
  | .nonAromatic  => "nonAromatic"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => runFullDemo
  | ["check-smiles", s] =>
    match parseSmilesStereo s with
    | .error err =>
      IO.println s!"[INVALID SMILES] {s}: {err}"
      return 1
    | .ok sm =>
      let m := sm.mol
      IO.println s!"[VERIFIED SMILES] {s}"
      IO.println s!"  Formula          : {m.formula}"
      IO.println s!"  Nominal Mass     : {m.nominalMass}"
      IO.println s!"  Atoms / Bonds    : {m.atoms.length} atoms, {m.bonds.length} bonds"
      IO.println s!"  ValidMolecule    : {decide m.ValidMolecule}"
      IO.println s!"  Net Charge       : {m.netCharge}"
      IO.println s!"  IHD              : {m.ihd}"
      IO.println s!"  Carbon Ox State  : {m.carbonOxidationState}"
      IO.println s!"  13C NMR Signals  : {delocalizedCarbon13NMRSignals m} (delocalized)"
      IO.println s!"  Aromaticity      : {aromToStr (classifyAromaticity m)}"
      IO.println s!"  Chiral Centers   : {reprStr (findChiralCenters m)}"
      IO.println s!"  SMILES Stereo    : chiralTags={reprStr sm.chiralTags}, ezBonds={reprStr sm.ezBonds}"
      IO.println s!"  RS Configs       : {reprStr (inferRSConfigs sm)}"
      let diags := diagnoseInvalidMolecule m
      if !diags.isEmpty then
        IO.println s!"  Diagnostics      : {reprStr diags}"
      match checkGrignardCompatibility m with
      | .compatible =>
        IO.println "  Grignard Check   : COMPATIBLE"
      | .rejected _ msg =>
        IO.println s!"  Grignard Check   : REJECTED ({msg})"
      return 0
  | ["check-smiles-json", s] =>
    match parseSmilesStereo s with
    | .error err =>
      IO.println ("{\"valid\":false,\"smiles\":\"" ++ jsonEscape s ++ "\",\"error\":\"" ++ jsonEscape err ++ "\"}")
      return 1
    | .ok sm =>
      let m := sm.mol
      let chirals := String.intercalate "," ((findChiralCenters m).map toString)
      let tags := String.intercalate "," (sm.chiralTags.map chiralTagToJson)
      let rsList := String.intercalate "," ((inferRSConfigs sm).map rsToJson)
      let ezs := String.intercalate "," (sm.ezBonds.map ezToJson)
      let diagList := String.intercalate ","
        ((diagnoseInvalidMolecule m).map fun d => "\"" ++ jsonEscape d ++ "\"")
      let (grigOk, grigMsg) :=
        match checkGrignardCompatibility m with
        | .compatible => ("true", "")
        | .rejected _ msg => ("false", msg)
      IO.println ("{\"valid\":" ++ toString (decide m.ValidMolecule) ++
        ",\"smiles\":\"" ++ jsonEscape s ++ "\"" ++
        ",\"formula\":\"" ++ jsonEscape m.formula ++ "\"" ++
        ",\"nominal_mass\":" ++ toString m.nominalMass ++
        ",\"atoms\":" ++ toString m.atoms.length ++
        ",\"bonds\":" ++ toString m.bonds.length ++
        ",\"net_charge\":" ++ toString m.netCharge ++
        ",\"ihd\":" ++ toString m.ihd ++
        ",\"carbon_os\":" ++ toString m.carbonOxidationState ++
        ",\"nmr_13c_delocalized\":" ++ toString (delocalizedCarbon13NMRSignals m) ++
        ",\"aromaticity\":\"" ++ aromToStr (classifyAromaticity m) ++ "\"" ++
        ",\"chiral_centers\":[" ++ chirals ++ "]" ++
        ",\"smiles_chiral_tags\":[" ++ tags ++ "]" ++
        ",\"rs_configs\":[" ++ rsList ++ "]" ++
        ",\"ez_bonds\":[" ++ ezs ++ "]" ++
        ",\"diagnostics\":[" ++ diagList ++ "]" ++
        ",\"grignard_compatible\":" ++ grigOk ++
        ",\"grignard_message\":\"" ++ jsonEscape grigMsg ++ "\"}")
      return 0
  | _ =>
    IO.println "Usage: orgchem [check-smiles <SMILES> | check-smiles-json <SMILES>]"
    return 1
