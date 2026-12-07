import Lean
import Orgchem.Molecule

namespace Orgchem
namespace Tactics

open Molecule

/-- Structured validity violation produced by `diagnoseInvalidMoleculeIssues`. -/
inductive MoleculeIssue where
  | bondOutOfBounds (idx u v numAtoms : Nat)
  | selfLoop (idx u : Nat)
  | duplicateBond (i j u v : Nat)
  | badFormalCharge (idx : Nat) (elem : Element) (formalCharge expectedFC : Int)
      (lonePairs bondOrderSum : Nat)
  | valenceExceeded (idx : Nat) (elem : Element) (valElectrons maxVal : Nat)
  deriving DecidableEq, Repr

def MoleculeIssue.format : MoleculeIssue → String
  | .bondOutOfBounds idx u v n =>
    s!"Bond #{idx} ({u}-{v}): atom index out of bounds (numAtoms={n})."
  | .selfLoop idx u =>
    s!"Bond #{idx} ({u}-{u}): self-loop bond on atom #{u}."
  | .duplicateBond i j u v =>
    s!"Duplicate bonds #{i} and #{j} connecting atoms #{u} and #{v}."
  | .badFormalCharge i elem fc expectedFC lp bSum =>
    s!"Atom #{i} ({elem.symbol}): formalCharge={fc}, expected={expectedFC} (LP={lp}, bondOrderSum={bSum})."
  | .valenceExceeded i elem valElectrons maxVal =>
    s!"Atom #{i} ({elem.symbol}): valence shell exceeded ({valElectrons} > max {maxVal})."

/-- Return structured validity violations for a `Molecule` (empty list means `ValidMolecule` holds). -/
def diagnoseInvalidMoleculeIssues (m : Molecule) : List MoleculeIssue :=
  let n := m.atoms.length
  let bondIssues : List MoleculeIssue :=
    (List.range m.bonds.length).filterMap fun idx =>
      match m.bonds[idx]? with
      | none => none
      | some b =>
        if b.u >= n || b.v >= n then
          some (.bondOutOfBounds idx b.u b.v n)
        else if b.u == b.v then
          some (.selfLoop idx b.u)
        else
          none
  let dupIssues : List MoleculeIssue :=
    (List.range m.bonds.length).flatMap fun i =>
      (List.range m.bonds.length).filterMap fun j =>
        if i < j then
          match m.bonds[i]?, m.bonds[j]? with
          | some bi, some bj =>
            if bi.connects bj.u bj.v then
              some (.duplicateBond i j bi.u bi.v)
            else none
          | _, _ => none
        else none
  let atomIssues : List MoleculeIssue :=
    (List.range n).flatMap fun i =>
      match m.atoms[i]? with
      | none => []
      | some a =>
        let bSum := m.bondOrderSum i
        let expectedFC : Int := (a.elem.valenceElectrons : Int) - (2 * a.lonePairs + bSum : Int)
        let fcIssue :=
          if a.formalCharge != expectedFC then
            [.badFormalCharge i a.elem a.formalCharge expectedFC a.lonePairs bSum]
          else []
        let valElectrons := 2 * (a.lonePairs + bSum)
        let valIssue :=
          if valElectrons > a.elem.maxValenceShell then
            [.valenceExceeded i a.elem valElectrons a.elem.maxValenceShell]
          else []
        fcIssue ++ valIssue
  bondIssues ++ dupIssues ++ atomIssues

/-- Return detailed human-readable diagnostics for any structural, charge, or valence violation
in a `Molecule` (empty list means `ValidMolecule` holds). -/
def diagnoseInvalidMolecule (m : Molecule) : List String :=
  (diagnoseInvalidMoleculeIssues m).map MoleculeIssue.format

section DiagnosticTactic

open Lean Elab Tactic Meta

private def decodeNat : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) e => (decodeNat e).map (· + 1)
  | _ => none

private def decodeInt : Expr → Option Int
  | .app (.const ``Int.ofNat _) e => (decodeNat e).map Int.ofNat
  | .app (.const ``Int.negSucc _) e => (decodeNat e).map Int.negSucc
  | _ => none

private def decodeElement : Expr → Option Element
  | .const ``Element.H _  => some .H
  | .const ``Element.C _  => some .C
  | .const ``Element.N _  => some .N
  | .const ``Element.O _  => some .O
  | .const ``Element.F _  => some .F
  | .const ``Element.Cl _ => some .Cl
  | .const ``Element.Br _ => some .Br
  | .const ``Element.I _  => some .I
  | .const ``Element.P _  => some .P
  | .const ``Element.S _  => some .S
  | .const ``Element.Si _ => some .Si
  | .const ``Element.Mg _ => some .Mg
  | _ => none

private def decodeIssue (e : Expr) : Option MoleculeIssue :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn, args with
  | .const ``MoleculeIssue.bondOutOfBounds _, #[a0, a1, a2, a3] => do
    pure (.bondOutOfBounds (← decodeNat a0) (← decodeNat a1) (← decodeNat a2) (← decodeNat a3))
  | .const ``MoleculeIssue.selfLoop _, #[a0, a1] => do
    pure (.selfLoop (← decodeNat a0) (← decodeNat a1))
  | .const ``MoleculeIssue.duplicateBond _, #[a0, a1, a2, a3] => do
    pure (.duplicateBond (← decodeNat a0) (← decodeNat a1) (← decodeNat a2) (← decodeNat a3))
  | .const ``MoleculeIssue.badFormalCharge _, #[a0, a1, a2, a3, a4, a5] => do
    pure (.badFormalCharge (← decodeNat a0) (← decodeElement a1) (← decodeInt a2)
      (← decodeInt a3) (← decodeNat a4) (← decodeNat a5))
  | .const ``MoleculeIssue.valenceExceeded _, #[a0, a1, a2, a3] => do
    pure (.valenceExceeded (← decodeNat a0) (← decodeElement a1) (← decodeNat a2) (← decodeNat a3))
  | _, _ => none

private def decodeIssueList : Expr → List MoleculeIssue
  | .app (.app (.app (.const ``List.cons _) _) hd) tl =>
    match decodeIssue hd with
    | some iss => iss :: decodeIssueList tl
    | none => decodeIssueList tl
  | _ => []

/-- Tactic for discharging decidable chemical validity goals.
When `ValidMolecule m` fails, runs `diagnoseInvalidMoleculeIssues m` to report the exact
violating atom/bond indices, formal charges, or hypervalent electron counts. -/
elab "chem_valid" : tactic => do
  try
    evalTactic (← `(tactic| decide))
  catch err =>
    let goal := (← getMainTarget).consumeMData
    if goal.isAppOfArity ``Molecule.ValidMolecule 1 then
      let mExpr := goal.appArg!
      let diagExpr := mkApp (mkConst ``diagnoseInvalidMoleculeIssues) mExpr
      let reduced ← Meta.reduce diagExpr
      let issues := decodeIssueList reduced
      if !issues.isEmpty then
        let msgs := issues.map MoleculeIssue.format
        throwError "chem_valid failed — molecule violates chemical validity:\n  {String.intercalate "\n  " msgs}"
    throw err

end DiagnosticTactic

end Tactics
end Orgchem
