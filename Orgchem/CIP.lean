import Orgchem.Molecule
import Orgchem.Substructure

namespace Orgchem

/-- Atomic number `Z` for Cahn-Ingold-Prelog (CIP) priority rules. -/
def Element.atomicNumber : Element → Nat
  | .H  => 1
  | .C  => 6
  | .N  => 7
  | .O  => 8
  | .F  => 9
  | .Mg => 12
  | .Si => 14
  | .P  => 15
  | .S  => 16
  | .Cl => 17
  | .Br => 35
  | .I  => 53

namespace CIP

open Molecule

/-- Insert `x` into a descending-sorted `List Nat`. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

/-- Sort a `List Nat` in descending order (for comparing highest atomic numbers first). -/
def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Lexicographical comparison on two `List Nat` (longer list wins on prefix tie). -/
def lexCmpNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => lexCmpNat xs ys
    | ord => ord

theorem lexCmpNat_self (xs : List Nat) : lexCmpNat xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [lexCmpNat, compare, compareOfLessAndEq, ih]

private theorem nat_compare_swap (x y : Nat) : compare x y = (compare y x).swap := by
  simp only [compare, compareOfLessAndEq]
  by_cases hxy : x < y
  · have h1 : ¬ y < x := by omega
    have h2 : y ≠ x := by omega
    simp [hxy, h1, h2, Ordering.swap]
  · by_cases hyx : y < x
    · have h1 : x ≠ y := by omega
      simp [hxy, hyx, h1, Ordering.swap]
    · have heq : x = y := by omega
      subst heq
      simp [Ordering.swap]

theorem lexCmpNat_swap (xs ys : List Nat) :
    lexCmpNat xs ys = (lexCmpNat ys xs).swap := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [lexCmpNat]
      rw [nat_compare_swap x y]
      cases hcmp : compare y x with
      | eq =>
        simp only [Ordering.swap]
        exact ih ys
      | lt => simp [Ordering.swap]
      | gt => simp [Ordering.swap]

/-- Repeat an item `k` times (for CIP phantom-atom multiplicity of double/triple bonds). -/
private def replicateItem {α : Type} (k : Nat) (p : α) : List α :=
  match k with
  | 0 => []
  | k' + 1 => p :: replicateItem k' p

/-- Expand one shell outward along `(visited, curr)` in `m`.
If `curr` already appears in `visited` (ring closure), expansion terminates after `curr`
contributes its atomic number in the current shell (IUPAC duplicate-atom termination).
Otherwise, a bond of order `ord` to `nxt ≠ parent` emits `ord.toNat` copies of `nxt`. -/
def cipShell (m : Molecule) (visited : List Nat) (curr : Nat) : List (List Nat × Nat) :=
  if visited.contains curr then
    []
  else
    (m.neighbors curr).flatMap fun (nxt, ord) =>
      if visited.head? == some nxt then []
      else replicateItem ord.toNat (curr :: visited, nxt)

/-- Return atomic number at atom index `i` (0 if out of bounds). -/
private def atomicNumAt (m : Molecule) (i : Nat) : Nat :=
  match m.atoms[i]? with
  | some a => a.elem.atomicNumber
  | none => 0

/-- Breadth-first shell-by-shell CIP priority comparison up to `depth` shells.
Each frontier element is a pair `(ancestorPath, currentAtom)`. -/
def cipCompareDepth (m : Molecule) :
    Nat → List (List Nat × Nat) → List (List Nat × Nat) → Ordering
  | 0, _, _ => .eq
  | _, [], [] => .eq
  | _, [], _ :: _ => .lt
  | _, _ :: _, [] => .gt
  | depth + 1, frontA, frontB =>
    let zA := sortDesc (frontA.map fun (_, curr) => atomicNumAt m curr)
    let zB := sortDesc (frontB.map fun (_, curr) => atomicNumAt m curr)
    match lexCmpNat zA zB with
    | .eq =>
      let nextA := frontA.flatMap fun (vis, curr) => cipShell m vis curr
      let nextB := frontB.flatMap fun (vis, curr) => cipShell m vis curr
      cipCompareDepth m depth nextA nextB
    | ord => ord

/-- Compare CIP priority of two substituents attached at atoms `a` and `b`
bonded to `center` (returning `.gt` if `a` outranks `b`, `.lt` if `b` outranks `a`). -/
def cipCompare (m : Molecule) (center a b : Nat) (depth : Nat := 4) : Ordering :=
  cipCompareDepth m depth [([center], a)] [([center], b)]

theorem cipCompareDepth_self (m : Molecule) (depth : Nat) (front : List (List Nat × Nat)) :
    cipCompareDepth m depth front front = .eq := by
  induction depth generalizing front with
  | zero => rfl
  | succ d ih =>
    cases front with
    | nil => rfl
    | cons hd tl =>
      simp only [cipCompareDepth, lexCmpNat_self]
      exact ih ((hd :: tl).flatMap fun (vis, curr) => cipShell m vis curr)

theorem cipCompare_self (m : Molecule) (center a : Nat) (depth : Nat := 4) :
    cipCompare m center a a depth = .eq :=
  cipCompareDepth_self m depth [([center], a)]

theorem cipCompareDepth_antisymm (m : Molecule) (depth : Nat)
    (frontA frontB : List (List Nat × Nat)) :
    cipCompareDepth m depth frontA frontB = (cipCompareDepth m depth frontB frontA).swap := by
  induction depth generalizing frontA frontB with
  | zero => rfl
  | succ d ih =>
    cases frontA with
    | nil =>
      cases frontB <;> rfl
    | cons ha ta =>
      cases frontB with
      | nil => rfl
      | cons hb tb =>
        simp only [cipCompareDepth]
        rw [lexCmpNat_swap]
        cases hlex : lexCmpNat
            (sortDesc ((hb :: tb).map fun (_, curr) => atomicNumAt m curr))
            (sortDesc ((ha :: ta).map fun (_, curr) => atomicNumAt m curr)) with
        | eq =>
          simp only [Ordering.swap]
          exact ih ((ha :: ta).flatMap fun (vis, curr) => cipShell m vis curr)
            ((hb :: tb).flatMap fun (vis, curr) => cipShell m vis curr)
        | lt => simp [Ordering.swap]
        | gt => simp [Ordering.swap]

theorem cipCompare_antisymm (m : Molecule) (center a b : Nat) (depth : Nat := 4) :
    cipCompare m center a b depth = (cipCompare m center b a depth).swap :=
  cipCompareDepth_antisymm m depth [([center], a)] [([center], b)]

/-- Check whether `center` has 4 neighbors that are pairwise distinct under CIP priority. -/
def isChiralCenterByCIP (m : Molecule) (center : Nat) (depth : Nat := 4) : Bool :=
  let nbrs := (m.neighbors center).map (·.1)
  match nbrs with
  | [n0, n1, n2, n3] =>
    cipCompare m center n0 n1 depth != .eq &&
    cipCompare m center n0 n2 depth != .eq &&
    cipCompare m center n0 n3 depth != .eq &&
    cipCompare m center n1 n2 depth != .eq &&
    cipCompare m center n1 n3 depth != .eq &&
    cipCompare m center n2 n3 depth != .eq
  | _ => false

/-- Return all stereogenic center atom indices detected by CIP rules in `m`. -/
def findChiralCenters (m : Molecule) (depth : Nat := 4) : List Nat :=
  (List.range m.atoms.length).filter fun i => isChiralCenterByCIP m i depth

end CIP
end Orgchem
