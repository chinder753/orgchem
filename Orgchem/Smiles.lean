import Lean
import Orgchem.Molecule
import Orgchem.Stereochem
import Orgchem.CIP

namespace Orgchem
namespace Smiles

open Molecule

/-- SMILES tetrahedral chirality marker (`@` = counterclockwise, `@@` = clockwise). -/
inductive ChiralTag where
  | ccw
  | cw
  deriving DecidableEq, Repr

/-- SMILES directional single-bond marker (`/` = up, `\` = down). -/
inductive BondDir where
  | up
  | down
  deriving DecidableEq, Repr

namespace BondDir

def flip : BondDir → BondDir
  | .up   => .down
  | .down => .up

end BondDir

/-- Parsed molecule together with SMILES stereochemical annotations. -/
structure StereoMolecule where
  mol : Molecule
  chiralTags : List (Nat × ChiralTag)
  ezBonds : List (Nat × Nat × Stereochem.EZConfig)
  deriving DecidableEq, Repr

/-- Default neutral bonding valence for organic-subset SMILES atoms. -/
def defaultValence : Element → Nat
  | .H  => 1
  | .C  => 4
  | .N  => 3
  | .O  => 2
  | .F  => 1
  | .Cl => 1
  | .Br => 1
  | .I  => 1
  | .P  => 3
  | .S  => 2
  | .Si => 4
  | .Mg => 2

/-- Compute lone pair count from element, formal charge, and total bond order:
from `FC = V - (2 * LP + B)`, we get `2 * LP = V - B - FC`. -/
def computeLonePairs (e : Element) (fc : Int) (bondSum : Nat) : Except String Nat :=
  let twoLP : Int := (e.valenceElectrons : Int) - (bondSum : Int) - fc
  if twoLP < 0 || twoLP % 2 != 0 then
    throw s!"Cannot assign integer lone pairs for {e.symbol} (charge={fc}, bondSum={bondSum})"
  else
    pure (twoLP.toNat / 2)

/-- Internal parser state for SMILES strings. -/
private structure ParseState where
  atoms : List (Element × Int × Option Nat × Bool) := [] -- (elem, fc, explicitH?, isArom)
  bonds : List Bond := []
  prevAtom : Option Nat := none
  pendingBond : Option BondOrder := none
  pendingDir : Option BondDir := none
  dirBonds : List (Nat × Nat × BondDir) := []
  chiralTags : List (Nat × ChiralTag) := []
  branchStack : List (Option Nat) := []
  ringOpen : List (Nat × Nat × Option BondOrder) := [] -- (digit, atomIdx, bondOrder?)

/-- Add a bond between `prev` and `curr` (if `prev` exists). -/
private def addPendingBond (st : ParseState) (curr : Nat) : ParseState :=
  match st.prevAtom with
  | none => { st with prevAtom := some curr, pendingBond := none, pendingDir := none }
  | some p =>
    let ord := st.pendingBond.getD .single
    let dirBonds' :=
      match st.pendingDir with
      | some d => st.dirBonds ++ [(p, curr, d)]
      | none => st.dirBonds
    { st with
      bonds := st.bonds ++ [⟨p, curr, ord⟩]
      dirBonds := dirBonds'
      prevAtom := some curr
      pendingBond := none
      pendingDir := none }

/-- Parse an element symbol at the head of a char list. -/
private def parseElement : List Char → Option (Element × List Char)
  | 'C' :: 'l' :: rest => some (.Cl, rest)
  | 'B' :: 'r' :: rest => some (.Br, rest)
  | 'S' :: 'i' :: rest => some (.Si, rest)
  | 'M' :: 'g' :: rest => some (.Mg, rest)
  | 'C' :: rest => some (.C, rest)
  | 'N' :: rest => some (.N, rest)
  | 'O' :: rest => some (.O, rest)
  | 'F' :: rest => some (.F, rest)
  | 'P' :: rest => some (.P, rest)
  | 'S' :: rest => some (.S, rest)
  | 'I' :: rest => some (.I, rest)
  | 'H' :: rest => some (.H, rest)
  | _ => none

/-- Parse a lowercase aromatic element symbol (`c`, `n`, `o`, `s`). -/
private def parseAromaticElement : List Char → Option (Element × List Char)
  | 'c' :: rest => some (.C, rest)
  | 'n' :: rest => some (.N, rest)
  | 'o' :: rest => some (.O, rest)
  | 's' :: rest => some (.S, rest)
  | _ => none

/-- Parse optional H count inside brackets, e.g. `H`, `H2`, `H3`. -/
private def parseBracketH : List Char → (Nat × List Char)
  | 'H' :: d :: rest =>
    if d.isDigit then (d.toNat - '0'.toNat, rest)
    else (1, d :: rest)
  | 'H' :: rest => (1, rest)
  | cs => (0, cs)

/-- Parse optional formal charge inside brackets, e.g. `+`, `-`, `+2`, `-2`, `++`, `--`. -/
private def parseBracketCharge : List Char → (Int × List Char)
  | '+' :: '+' :: rest => (2, rest)
  | '-' :: '-' :: rest => (-2, rest)
  | '+' :: d :: rest =>
    if d.isDigit then ((d.toNat - '0'.toNat : Int), rest)
    else (1, d :: rest)
  | '-' :: d :: rest =>
    if d.isDigit then (-((d.toNat - '0'.toNat : Int)), rest)
    else (-1, d :: rest)
  | '+' :: rest => (1, rest)
  | '-' :: rest => (-1, rest)
  | cs => (0, cs)

/-- Parse optional `@` / `@@` tetrahedral chirality tag inside bracket atoms. -/
private def parseChiralTag : List Char → (Option ChiralTag × List Char)
  | '@' :: '@' :: rest => (some .cw, rest)
  | '@' :: rest        => (some .ccw, rest)
  | cs                 => (none, cs)

/-- Parse a bracket atom `[Element (@|@@?) (H n?) (charge?)]` (including `[nH]`). -/
private def parseBracketAtom (cs : List Char) :
    Except String (Element × Int × Nat × Bool × Option ChiralTag × List Char) :=
  let parsed :=
    match parseElement cs with
    | some (e, rest) => some (e, false, rest)
    | none => (parseAromaticElement cs).map fun (e, rest) => (e, true, rest)
  match parsed with
  | none => throw s!"Expected element inside bracket atom near '{String.ofList (cs.take 6)}'"
  | some (elem, isArom, rest1) =>
    let (tag?, rest2) := parseChiralTag rest1
    let (hCount, rest3) := parseBracketH rest2
    let (charge, rest4) := parseBracketCharge rest3
    match rest4 with
    | ']' :: rest5 => pure (elem, charge, hCount, isArom, tag?, rest5)
    | _ => throw s!"Expected ']' closing bracket atom near '{String.ofList (rest4.take 6)}'"

/-- Handle a ring closure digit `1`..`9`. -/
private def handleRingDigit (st : ParseState) (digit : Nat) : Except String ParseState :=
  match st.prevAtom with
  | none => throw s!"Ring closure digit {digit} without preceding atom"
  | some curr =>
    match st.ringOpen.find? (fun (d, _, _) => d == digit) with
    | none =>
      pure { st with
        ringOpen := (digit, curr, st.pendingBond) :: st.ringOpen
        pendingBond := none }
    | some (_, openIdx, openOrd) =>
      if openIdx == curr then
        throw s!"Self-loop ring closure on digit {digit}"
      else
        let ord := st.pendingBond.orElse (fun _ => openOrd) |>.getD .single
        let remaining := st.ringOpen.filter (fun (d, _, _) => d != digit)
        pure { st with
          bonds := st.bonds ++ [⟨openIdx, curr, ord⟩]
          ringOpen := remaining
          pendingBond := none }

/-- Recursive SMILES lexer/parser loop. -/
private def parseLoop (fuel : Nat) (cs : List Char) (st : ParseState) : Except String ParseState :=
  match fuel with
  | 0 => throw "SMILES parser ran out of fuel"
  | fuel' + 1 =>
    match cs with
    | [] =>
      if !st.branchStack.isEmpty then
        throw "Unclosed branch '(' in SMILES"
      else if !st.ringOpen.isEmpty then
        throw "Unclosed ring digit in SMILES"
      else
        pure st
    | ' ' :: rest | '\t' :: rest => parseLoop fuel' rest st
    | '-' :: rest => parseLoop fuel' rest { st with pendingBond := some .single, pendingDir := none }
    | '=' :: rest => parseLoop fuel' rest { st with pendingBond := some .double, pendingDir := none }
    | '#' :: rest => parseLoop fuel' rest { st with pendingBond := some .triple, pendingDir := none }
    | '/' :: rest => parseLoop fuel' rest { st with pendingBond := some .single, pendingDir := some .up }
    | '\\' :: rest => parseLoop fuel' rest { st with pendingBond := some .single, pendingDir := some .down }
    | '.' :: rest => parseLoop fuel' rest { st with prevAtom := none, pendingBond := none, pendingDir := none }
    | '(' :: rest =>
      parseLoop fuel' rest { st with branchStack := st.prevAtom :: st.branchStack }
    | ')' :: rest =>
      match st.branchStack with
      | [] => throw "Unmatched ')' in SMILES"
      | saved :: stack' =>
        parseLoop fuel' rest { st with prevAtom := saved, pendingBond := none, pendingDir := none, branchStack := stack' }
    | '[' :: rest => do
      let (elem, charge, hCount, isArom, tag?, rest') ← parseBracketAtom rest
      let idx := st.atoms.length
      let tags' := match tag? with
        | some t => st.chiralTags ++ [(idx, t)]
        | none => st.chiralTags
      let st1 := { st with atoms := st.atoms ++ [(elem, charge, some hCount, isArom)], chiralTags := tags' }
      let st2 := addPendingBond st1 idx
      parseLoop fuel' rest' st2
    | c :: rest =>
      if c.isDigit && c != '0' then do
        let digit := c.toNat - '0'.toNat
        let st' ← handleRingDigit st digit
        parseLoop fuel' rest st'
      else
        match parseElement (c :: rest) with
        | some (elem, rest') =>
          let idx := st.atoms.length
          let st1 := { st with atoms := st.atoms ++ [(elem, 0, none, false)] }
          let st2 := addPendingBond st1 idx
          parseLoop fuel' rest' st2
        | none =>
          match parseAromaticElement (c :: rest) with
          | some (elem, rest') =>
            let idx := st.atoms.length
            let st1 := { st with atoms := st.atoms ++ [(elem, 0, none, true)] }
            let st2 := addPendingBond st1 idx
            parseLoop fuel' rest' st2
          | none =>
            throw s!"Unexpected character '{c}' in SMILES"

/-- Compute explicit bond-order sum for atom index `i` from a bond list. -/
private def explicitBondSum (bonds : List Bond) (i : Nat) : Nat :=
  (bonds.map (fun b => b.incidentOrder i)).sum

/-- Backtracking perfect-matching Kekuléizer for aromatic rings. -/
private def kekulizeAux : Nat → List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | fuel + 1, u :: rest, edges =>
    let rec tryEdges : List (Nat × Nat) → Option (List (Nat × Nat))
      | [] => none
      | (a, b) :: es =>
        if a == u && rest.contains b then
          match kekulizeAux fuel (rest.filter (· != b)) edges with
          | some sol => some ((a, b) :: sol)
          | none => tryEdges es
        else if b == u && rest.contains a then
          match kekulizeAux fuel (rest.filter (· != a)) edges with
          | some sol => some ((a, b) :: sol)
          | none => tryEdges es
        else
          tryEdges es
    tryEdges edges

private def applyKekule (st : ParseState) : Except String (List Bond) := do
  let needed : List Nat :=
    (List.range st.atoms.length).filter fun i =>
      match st.atoms[i]? with
      | some (elem, _, explicitH?, true) =>
        match explicitH? with
        | some _ => false
        | none => elem == .C || (elem == .N && explicitBondSum st.bonds i == 2)
      | _ => false
  if needed.isEmpty then
    pure st.bonds
  else
    let candEdges : List (Nat × Nat) :=
      st.bonds.filterMap fun b =>
        if b.order == .single && needed.contains b.u && needed.contains b.v then
          some (b.u, b.v)
        else none
    match kekulizeAux (needed.length + 1) needed candEdges with
    | none => throw "Failed to Kekulize aromatic ring system"
    | some matched =>
      pure (st.bonds.map fun b =>
        if matched.any (fun (x, y) => b.connects x y) then { b with order := .double } else b)

private def dirFrom (dirBonds : List (Nat × Nat × BondDir)) (center nbr : Nat) :
    Option BondDir :=
  match dirBonds.find? (fun (u, v, _) => u == center && v == nbr) with
  | some (_, _, d) => some d
  | none =>
    match dirBonds.find? (fun (u, v, _) => u == nbr && v == center) with
    | some (_, _, d) => some d.flip
    | none => none

private def highestPriorityDir (m : Molecule) (dirBonds : List (Nat × Nat × BondDir))
    (center otherEnd : Nat) : Option BondDir :=
  let subs := (m.neighbors center).filterMap fun (w, _) =>
    if w == otherEnd then none else some w
  match subs with
  | [a] => dirFrom dirBonds center a
  | [a, b] =>
    let (hi, lo) :=
      match CIP.cipCompare m center a b with
      | .lt => (b, a)
      | _ => (a, b)
    match dirFrom dirBonds center hi with
    | some d => some d
    | none => (dirFrom dirBonds center lo).map BondDir.flip
  | _ => none

/-- Infer `(u, v, E/Z)` stereochemistry for alkene double bonds from SMILES `/` and `\` markers. -/
def inferEZBonds (m : Molecule) (dirBonds : List (Nat × Nat × BondDir)) :
    List (Nat × Nat × Stereochem.EZConfig) :=
  m.bonds.filterMap fun b =>
    if b.order == .double && m.elemAt? b.u == some .C && m.elemAt? b.v == some .C then
      match highestPriorityDir m dirBonds b.u b.v, highestPriorityDir m dirBonds b.v b.u with
      | some dU, some dV =>
        let cfg := if dU == dV then Stereochem.EZConfig.Z else Stereochem.EZConfig.E
        some (b.u, b.v, cfg)
      | _, _ => none
    else none

/-- Count CIP ascending-priority inversions (`i < j` with `rank(s_i) < rank(s_j)`) across the 6 pairs
of a tetrahedral 4-tuple `[s0, s1, s2, s3]`. Returns `none` if any two substituents tie under CIP. -/
def cipInversions4 (m : Molecule) (center s0 s1 s2 s3 : Nat) (depth : Nat := 4) : Option Nat :=
  let pairs := [(s0, s1), (s0, s2), (s0, s3), (s1, s2), (s1, s3), (s2, s3)]
  pairs.foldlM (fun acc (a, b) =>
    match CIP.cipCompare m center a b depth with
    | .eq => none
    | .lt => some (acc + 1)
    | .gt => some acc) 0

/-- Derive `(R)`/`(S)` configuration at chiral atom `center` from its graph CIP priorities
and SMILES `@`/`@@` tag, converting `m.neighbors center` into Daylight viewing order
(placing bracket-H first if `center` is root, or second after the incoming bond otherwise). -/
def inferRSAt (m : Molecule) (center : Nat) (tag : ChiralTag) : Option Stereochem.Orientation :=
  match (m.neighbors center).map (·.1) with
  | [n0, n1, n2, n3] =>
    let hasIncoming := [n0, n1, n2, n3].any (· < center)
    let hasLastH := m.elemAt? n3 == some .H
    let (s0, s1, s2, s3) :=
      if hasLastH then
        if hasIncoming then (n0, n3, n1, n2)
        else (n3, n0, n1, n2)
      else
        (n0, n1, n2, n3)
    match cipInversions4 m center s0 s1 s2 s3 with
    | none => none
    | some inv =>
      let evenInv := inv % 2 == 0
      some (match tag, evenInv with
        | .cw,  true  => .R
        | .ccw, true  => .S
        | .cw,  false => .S
        | .ccw, false => .R)
  | _ => none

/-- Infer `(atomIdx, R/S)` configurations for all annotated `@`/`@@` stereocenters in `sm`. -/
def inferRSConfigs (sm : StereoMolecule) : List (Nat × Stereochem.Orientation) :=
  sm.chiralTags.filterMap fun (center, tag) =>
    (inferRSAt sm.mol center tag).map fun ori => (center, ori)

/-- Parse a SMILES string into a `StereoMolecule` (molecular graph + `@`/`@@` + `E`/`Z` tags). -/
def parseSmilesStereo (s : String) : Except String StereoMolecule := do
  let cs := s.toList
  let st ← parseLoop (cs.length + 1) cs {}
  let heavyCount := st.atoms.length
  let kekBonds ← applyKekule st
  let mut allAtoms : List Atom := []
  let mut allBonds : List Bond := kekBonds
  let mut hToAdd : List (Nat × Nat) := []
  let mut idx := 0
  for (elem, fc, explicitH?, _) in st.atoms do
    let expBonds := explicitBondSum kekBonds idx
    let numH : Nat :=
      match explicitH? with
      | some h => h
      | none =>
        let target := defaultValence elem
        if expBonds < target then target - expBonds else 0
    let totalBondSum := expBonds + numH
    let lp ← computeLonePairs elem fc totalBondSum
    allAtoms := allAtoms ++ [{ elem := elem, lonePairs := lp, formalCharge := fc }]
    if numH > 0 then
      hToAdd := hToAdd ++ [(idx, numH)]
    idx := idx + 1
  let mut nextIdx := heavyCount
  for (parentIdx, numH) in hToAdd do
    for _ in List.range numH do
      allAtoms := allAtoms ++ [{ elem := .H, lonePairs := 0, formalCharge := 0 }]
      allBonds := allBonds ++ [⟨parentIdx, nextIdx, .single⟩]
      nextIdx := nextIdx + 1
  let mol : Molecule := { atoms := allAtoms, bonds := allBonds }
  if decide mol.ValidMolecule then
    let ez := inferEZBonds mol st.dirBonds
    pure { mol := mol, chiralTags := st.chiralTags, ezBonds := ez }
  else
    throw s!"Parsed SMILES '{s}' failed ValidMolecule check (e.g. valence/octet violation)"

/-- Parse a SMILES string into a fully hydrogens-completed, lone-pair-assigned `Molecule`. -/
def parseSmiles (s : String) : Except String Molecule :=
  (parseSmilesStereo s).map (·.mol)

/-! ### Compile-Time `mol!"..."` Syntax Macro -/

/-- Compile-time SMILES literal syntax: `mol!"CC(=O)CCO"` parses at elaboration time
and embeds the verified `Molecule` AST directly, failing compilation on invalid SMILES! -/
syntax (name := molLit) "mol!" str : term

open Lean Elab Term Meta in
private def elemToExpr : Element → Expr
  | .H  => mkConst ``Element.H
  | .C  => mkConst ``Element.C
  | .N  => mkConst ``Element.N
  | .O  => mkConst ``Element.O
  | .F  => mkConst ``Element.F
  | .Cl => mkConst ``Element.Cl
  | .Br => mkConst ``Element.Br
  | .I  => mkConst ``Element.I
  | .P  => mkConst ``Element.P
  | .S  => mkConst ``Element.S
  | .Si => mkConst ``Element.Si
  | .Mg => mkConst ``Element.Mg

open Lean Elab Term Meta in
private def bondOrderToExpr : BondOrder → Expr
  | .single => mkConst ``BondOrder.single
  | .double => mkConst ``BondOrder.double
  | .triple => mkConst ``BondOrder.triple

open Lean Elab Term Meta in
private def intToExpr (z : Int) : Expr :=
  if z >= 0 then
    mkApp (mkConst ``Int.ofNat) (mkNatLit z.toNat)
  else
    mkApp (mkConst ``Int.negSucc) (mkNatLit ((-z).toNat - 1))

open Lean Elab Term Meta in
private def atomToExpr (a : Atom) : Expr :=
  mkApp3 (mkConst ``Atom.mk) (elemToExpr a.elem) (mkNatLit a.lonePairs) (intToExpr a.formalCharge)

open Lean Elab Term Meta in
private def bondToExpr (b : Bond) : Expr :=
  mkApp3 (mkConst ``Bond.mk) (mkNatLit b.u) (mkNatLit b.v) (bondOrderToExpr b.order)

open Lean Elab Term Meta in
private def listToExpr (ty : Expr) (elems : List Expr) : Expr :=
  elems.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty e acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

open Lean Elab Term Meta in
private def moleculeToExpr (m : Molecule) : Expr :=
  let atomsExpr := listToExpr (mkConst ``Atom) (m.atoms.map atomToExpr)
  let bondsExpr := listToExpr (mkConst ``Bond) (m.bonds.map bondToExpr)
  mkApp2 (mkConst ``Molecule.mk) atomsExpr bondsExpr

open Lean Elab Term Meta in
@[term_elab molLit]
def elabMolLit : TermElab := fun stx _expectedType? => do
  match stx with
  | `(mol! $s:str) =>
    let smilesStr := s.getString
    match parseSmiles smilesStr with
    | .ok mol => return moleculeToExpr mol
    | .error err => throwError s!"Invalid SMILES \"{smilesStr}\": {err}"
  | _ => throwUnsupportedSyntax

end Smiles
end Orgchem
