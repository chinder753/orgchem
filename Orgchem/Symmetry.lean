import Orgchem.Molecule
import Orgchem.Substructure

namespace Orgchem
namespace Symmetry

open Molecule

/-- An explicit graph isomorphism between two molecules `m₁` and `m₂`,
bijecting atom indices while preserving atom records and bond orders. -/
structure MolIso (m₁ m₂ : Molecule) where
  toFun : Nat → Nat
  invFun : Nat → Nat
  len_eq : m₁.atoms.length = m₂.atoms.length
  toFun_lt : ∀ i, i < m₁.atoms.length → toFun i < m₂.atoms.length
  invFun_lt : ∀ j, j < m₂.atoms.length → invFun j < m₁.atoms.length
  left_inv : ∀ i, i < m₁.atoms.length → invFun (toFun i) = i
  right_inv : ∀ j, j < m₂.atoms.length → toFun (invFun j) = j
  preserves_atom : ∀ i (hi : i < m₁.atoms.length),
    m₂.atoms[toFun i]'(toFun_lt i hi) = m₁.atoms[i]'hi
  preserves_bond : ∀ u v, u < m₁.atoms.length → v < m₁.atoms.length →
    m₂.bondBetween (toFun u) (toFun v) = m₁.bondBetween u v

/-- Molecular graph equivalence (`m₁ ≃ m₂`) via existence of a `MolIso`. -/
def MolEquiv (m₁ m₂ : Molecule) : Prop :=
  Nonempty (MolIso m₁ m₂)

/-- Identity isomorphism on a molecule. -/
def MolIso.refl (m : Molecule) : MolIso m m where
  toFun := id
  invFun := id
  len_eq := rfl
  toFun_lt := fun _ h => h
  invFun_lt := fun _ h => h
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  preserves_atom := fun _ _ => rfl
  preserves_bond := fun _ _ _ _ => rfl

/-- Inverse of a molecular isomorphism. -/
def MolIso.symm {m₁ m₂ : Molecule} (iso : MolIso m₁ m₂) : MolIso m₂ m₁ where
  toFun := iso.invFun
  invFun := iso.toFun
  len_eq := iso.len_eq.symm
  toFun_lt := iso.invFun_lt
  invFun_lt := iso.toFun_lt
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  preserves_atom := by
    intro j hj
    have hi : iso.invFun j < m₁.atoms.length := iso.invFun_lt j hj
    have hat := iso.preserves_atom (iso.invFun j) hi
    have hr := iso.right_inv j hj
    simp only [hr] at hat
    exact hat.symm
  preserves_bond := by
    intro u v hu hv
    have hu' := iso.invFun_lt u hu
    have hv' := iso.invFun_lt v hv
    have hb := iso.preserves_bond (iso.invFun u) (iso.invFun v) hu' hv'
    rw [iso.right_inv u hu, iso.right_inv v hv] at hb
    exact hb.symm

/-- Composition of two molecular isomorphisms. -/
def MolIso.trans {m₁ m₂ m₃ : Molecule} (f : MolIso m₁ m₂) (g : MolIso m₂ m₃) : MolIso m₁ m₃ where
  toFun := fun i => g.toFun (f.toFun i)
  invFun := fun k => f.invFun (g.invFun k)
  len_eq := f.len_eq.trans g.len_eq
  toFun_lt := fun i hi => g.toFun_lt _ (f.toFun_lt i hi)
  invFun_lt := fun k hk => f.invFun_lt _ (g.invFun_lt k hk)
  left_inv := by
    intro i hi
    rw [g.left_inv _ (f.toFun_lt i hi), f.left_inv i hi]
  right_inv := by
    intro k hk
    rw [f.right_inv _ (g.invFun_lt k hk), g.right_inv k hk]
  preserves_atom := by
    intro i hi
    have hfi := f.toFun_lt i hi
    exact (g.preserves_atom (f.toFun i) hfi).trans (f.preserves_atom i hi)
  preserves_bond := by
    intro u v hu hv
    have h1 := g.preserves_bond (f.toFun u) (f.toFun v) (f.toFun_lt u hu) (f.toFun_lt v hv)
    have h2 := f.preserves_bond u v hu hv
    exact h1.trans h2

theorem MolEquiv.refl (m : Molecule) : MolEquiv m m :=
  ⟨MolIso.refl m⟩

theorem MolEquiv.symm {m₁ m₂ : Molecule} (h : MolEquiv m₁ m₂) : MolEquiv m₂ m₁ :=
  h.elim fun iso => ⟨iso.symm⟩

theorem MolEquiv.trans {m₁ m₂ m₃ : Molecule} (h₁ : MolEquiv m₁ m₂) (h₂ : MolEquiv m₂ m₃) :
    MolEquiv m₁ m₃ :=
  h₁.elim fun f => h₂.elim fun g => ⟨f.trans g⟩

/-! ### Heavy-Atom Automorphism Orbits & 13C NMR Chemical Equivalence -/

/-- Compressed heavy-atom vertex storing element, lone pairs, formal charge,
and attached hydrogen count for fast automorphism search. -/
structure HeavyAtom where
  origIdx : Nat
  elem : Element
  lonePairs : Nat
  formalCharge : Int
  hCount : Nat
  deriving DecidableEq, Repr

/-- Heavy-atom skeleton graph (all non-H atoms and bonds between them). -/
structure HeavySkeleton where
  atoms : List HeavyAtom
  bonds : List Bond
  deriving DecidableEq, Repr

end Symmetry

/-- Extract the heavy-atom skeleton of `m`, collapsing terminal hydrogens onto
each heavy atom's `hCount` invariant. -/
def Molecule.heavySkeleton (m : Molecule) : Symmetry.HeavySkeleton :=
  let heavyOrigIndices : List Nat :=
    (List.range m.atoms.length).filter fun i =>
      match m.atoms[i]? with
      | some a => a.elem != .H
      | none => false
  let heavyAtoms : List Symmetry.HeavyAtom :=
    heavyOrigIndices.filterMap fun origIdx =>
      match m.atoms[origIdx]? with
      | some a =>
        let hCount := (m.neighborsOf origIdx .H .single).length
        some {
          origIdx := origIdx
          elem := a.elem
          lonePairs := a.lonePairs
          formalCharge := a.formalCharge
          hCount := hCount
        }
      | none => none
  let heavyBonds : List Bond :=
    m.bonds.filterMap fun b =>
      match heavyOrigIndices.idxOf? b.u, heavyOrigIndices.idxOf? b.v with
      | some u', some v' => some { b with u := u', v := v' }
      | _, _ => none
  { atoms := heavyAtoms, bonds := heavyBonds }

namespace Symmetry
namespace HeavySkeleton

/-- Bond order between heavy-atom indices `u` and `v`. -/
def bondBetween (sk : HeavySkeleton) (u v : Nat) : Option BondOrder :=
  (sk.bonds.find? (fun b => b.connects u v)).map (·.order)

/-- Heavy-atom degree (number of heavy neighbors). -/
def heavyDegree (sk : HeavySkeleton) (i : Nat) : Nat :=
  (sk.bonds.filter (fun b => b.u == i || b.v == i)).length

/-- Sum of heavy-atom bond orders incident to `i`. -/
def heavyBondSum (sk : HeavySkeleton) (i : Nat) : Nat :=
  (sk.bonds.map (fun b => b.incidentOrder i)).sum

/-- Neighbors of `i` in `sk` connected by an edge of exact order `ord`. -/
def heavyNeighborsOfOrder (sk : HeavySkeleton) (i : Nat) (ord : BondOrder) : List Nat :=
  sk.bonds.filterMap fun b =>
    if b.order == ord then
      if b.u == i then some b.v
      else if b.v == i then some b.u
      else none
    else none

/-- All heavy-atom neighbors of vertex `i` in `sk`. -/
def heavyNeighbors (sk : HeavySkeleton) (i : Nat) : List Nat :=
  sk.bonds.filterMap fun b =>
    if b.u == i then some b.v
    else if b.v == i then some b.u
    else none

/-- Structurally recursive cycle-path enumeration starting from `v0` and visiting
only vertices strictly larger than `v0` (so each cycle is anchored at its minimum vertex). -/
private def walkCycles (sk : HeavySkeleton) (v0 : Nat) :
    Nat → Nat → List Nat → List (List Nat)
  | 0, curr, revPath =>
    if (sk.bondBetween curr v0).isSome then [revPath.reverse] else []
  | rem + 1, curr, revPath =>
    (sk.heavyNeighbors curr).flatMap fun nxt =>
      if nxt > v0 && !(revPath.contains nxt) then
        walkCycles sk v0 rem nxt (nxt :: revPath)
      else
        []

/-- Enumerate simple cycles of exact length `k` (`k ≥ 3`) in `sk`. -/
def findCyclesOfLength (sk : HeavySkeleton) (k : Nat) : List (List Nat) :=
  if k > sk.atoms.length then []
  else
    match k with
    | 0 | 1 | 2 => []
    | k' + 1 =>
      (List.range sk.atoms.length).flatMap fun v0 =>
        (sk.heavyNeighbors v0).flatMap fun v1 =>
          if v1 > v0 then
            walkCycles sk v0 (k' - 1) v1 [v1, v0]
          else
            []

/-- π-electron contribution of cycle vertex `curr` between cycle neighbors `prev` and `next`. -/
def vertexPiContrib (sk : HeavySkeleton) (prev curr next : Nat) : Option Nat :=
  match sk.bondBetween prev curr, sk.bondBetween curr next, sk.atoms[curr]? with
  | some o1, some o2, some a =>
    if o1 == .double && o2 == .single then some 1
    else if o1 == .single && o2 == .double then some 1
    else if o1 == .single && o2 == .single then
      if a.lonePairs > 0 then some 2
      else if a.elem == .C && a.formalCharge == 1 && sk.heavyDegree curr + a.hCount == 3 then some 0
      else none
    else none
  | _, _, _ => none

private def cycleTriples : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: rest =>
    let rec go (first second : Nat) : Nat → List Nat → List (Nat × Nat × Nat)
      | prev, [] => [(prev, first, second)]
      | prev, [last] => [(prev, last, first), (last, first, second)]
      | prev, x :: y :: zs => (prev, x, y) :: go first second x (y :: zs)
    (a, b, c) :: go a b b (c :: rest)
  | _ => []

/-- Compute total π-electrons of a conjugated cycle, or `none` if conjugation breaks. -/
def cyclePiCount (sk : HeavySkeleton) (cyc : List Nat) : Option Nat :=
  let triples := cycleTriples cyc
  let rec sumTriples : List (Nat × Nat × Nat) → Option Nat
    | [] => some 0
    | (p, c, n) :: rest =>
      match sk.vertexPiContrib p c n, sumTriples rest with
      | some w, some acc => some (w + acc)
      | _, _ => none
  sumTriples triples

private def cycleEdgesAux (first : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | [last] => [(last, first)]
  | x :: y :: rest => (x, y) :: cycleEdgesAux first (y :: rest)

private def cycleEdges : List Nat → List (Nat × Nat)
  | [] => []
  | first :: rest => cycleEdgesAux first (first :: rest)

private def dedupUndirectedEdges (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  edges.foldl (fun acc (u, v) =>
    let e := if u ≤ v then (u, v) else (v, u)
    if acc.contains e then acc else e :: acc) []

/-- Collect all unique undirected edges belonging to Hückel-aromatic (`4k+2` π) 5-, 6-, 7-, 9-, or 10-membered
conjugated cycles (benzene, pyridine, pyrrole, furan, `Cp-`, tropylium, naphthalene, indole, quinoline). -/
def aromaticEdges (sk : HeavySkeleton) : List (Nat × Nat) :=
  let raw := [5, 6, 7, 9, 10].flatMap fun len =>
    (sk.findCyclesOfLength len).flatMap fun cyc =>
      match sk.cyclePiCount cyc with
      | some pi =>
        if pi > 0 && pi % 4 == 2 then cycleEdges cyc else []
      | none => []
  dedupUndirectedEdges raw

private def isAromaticEdge (aromEdges : List (Nat × Nat)) (u v : Nat) : Bool :=
  aromEdges.any fun (a, b) => (a == u && b == v) || (a == v && b == u)

/-- Resonance-averaged bond key: `15` (bond order `1.5`) for aromatic edges,
otherwise `10 * bondOrder`. -/
def delocalizedBondKey (sk : HeavySkeleton) (aromEdges : List (Nat × Nat)) (u v : Nat) :
    Option Nat :=
  if isAromaticEdge aromEdges u v then
    some 15
  else
    (sk.bondBetween u v).map fun o => 10 * o.toNat

/-- Sum of resonance-averaged bond keys incident to heavy atom `i`. -/
private def delocalizedBondKeySum (sk : HeavySkeleton) (aromEdges : List (Nat × Nat))
    (i : Nat) : Nat :=
  ((List.range sk.atoms.length).filterMap fun j =>
    sk.delocalizedBondKey aromEdges i j).sum

/-- Generic signature + backtracking automorphism search parameterized by a bond-key function. -/
private def atomSignatureWith (sk : HeavySkeleton) (bondKeySum : Nat → Nat) (i : Nat) :
    Option (Element × Nat × Int × Nat × Nat × Nat) :=
  sk.atoms[i]?.map fun a =>
    (a.elem, a.lonePairs, a.formalCharge, a.hCount, sk.heavyDegree i, bondKeySum i)

private def checkPartialBondsWithAux (bondKey : Nat → Nat → Option Nat) (idx cand : Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | k, prevCand :: rest =>
    (bondKey idx k == bondKey cand prevCand) &&
    checkPartialBondsWithAux bondKey idx cand (k - 1) rest

private def checkPartialBondsWith (bondKey : Nat → Nat → Option Nat) (idx cand : Nat)
    (revAssigned : List Nat) : Bool :=
  match revAssigned with
  | [] => true
  | _ => checkPartialBondsWithAux bondKey idx cand (idx - 1) revAssigned

private def searchAutosWith (sk : HeavySkeleton)
    (sigFn : Nat → Option (Element × Nat × Int × Nat × Nat × Nat))
    (bondKey : Nat → Nat → Option Nat) (n : Nat) :
    Nat → Nat → List Nat → List (List Nat)
  | 0, _, revAssigned => [revAssigned.reverse]
  | fuel + 1, idx, revAssigned =>
    let sigIdx := sigFn idx
    (List.range n).flatMap fun cand =>
      if revAssigned.contains cand then
        []
      else if sigFn cand != sigIdx then
        []
      else if checkPartialBondsWith bondKey idx cand revAssigned then
        searchAutosWith sk sigFn bondKey n fuel (idx + 1) (cand :: revAssigned)
      else
        []

/-- Backtracking search for all localized automorphisms of `sk`. -/
def heavyAutomorphisms (sk : HeavySkeleton) : List (List Nat) :=
  let n := sk.atoms.length
  let sigFn := atomSignatureWith sk sk.heavyBondSum
  let bondKey := fun u v => (sk.bondBetween u v).map (·.toNat)
  searchAutosWith sk sigFn bondKey n n 0 []

/-- Resonance-averaged signature for delocalized automorphisms:
aromatic carbons normalize localized Kekulé lonePairs/formalCharge to `(0, 0)` since π-density is delocalized,
while non-aromatic atoms and heteroatoms retain exact `(lonePairs, formalCharge)`. -/
private def delocalizedAtomSignature (sk : HeavySkeleton) (aromEdges : List (Nat × Nat))
    (i : Nat) : Option (Element × Nat × Int × Nat × Nat × Nat) :=
  let onAromRing := aromEdges.any fun (u, v) => u == i || v == i
  sk.atoms[i]?.map fun a =>
    let (lp, fc) := if onAromRing && a.elem == .C then (0, (0 : Int)) else (a.lonePairs, a.formalCharge)
    (a.elem, lp, fc, a.hCount, sk.heavyDegree i, delocalizedBondKeySum sk aromEdges i)

/-- Backtracking search for all resonance-averaged (delocalized aromatic) automorphisms of `sk`. -/
def delocalizedAutomorphisms (sk : HeavySkeleton) : List (List Nat) :=
  let n := sk.atoms.length
  let arom := sk.aromaticEdges
  let sigFn := delocalizedAtomSignature sk arom
  let bondKey := sk.delocalizedBondKey arom
  searchAutosWith sk sigFn bondKey n n 0 []

end HeavySkeleton

private def countCarbonOrbits (sk : HeavySkeleton) (autos : List (List Nat)) : Nat :=
  let carbonIndices := (List.range sk.atoms.length).filter fun i =>
    match sk.atoms[i]? with
    | some a => a.elem == .C
    | none => false
  let orbitReps := carbonIndices.map fun i =>
    let orbit := autos.filterMap fun p => p[i]?
    orbit.foldl Nat.min i
  let uniqueReps := orbitReps.foldl
    (fun acc rep => if acc.contains rep then acc else rep :: acc) []
  uniqueReps.length

/-- Compute the number of chemically inequivalent ¹³C NMR signals in `m`
under localized Kekulé bonding. -/
def carbon13NMRSignals (m : Molecule) : Nat :=
  let sk := m.heavySkeleton
  countCarbonOrbits sk sk.heavyAutomorphisms

/-- Compute the number of chemically inequivalent ¹³C NMR signals in `m`
with resonance-averaged (delocalized) aromatic bond equivalence. -/
def delocalizedCarbon13NMRSignals (m : Molecule) : Nat :=
  let sk := m.heavySkeleton
  countCarbonOrbits sk sk.delocalizedAutomorphisms

/-- Filter candidate `(name, molecule)` pairs to those matching an observed
number of ¹³C NMR signals. -/
def filterByCarbon13NMR (candidates : List (String × Molecule)) (targetSignals : Nat) :
    List String :=
  candidates.filterMap fun (name, m) =>
    if carbon13NMRSignals m == targetSignals then some name else none

end Symmetry
end Orgchem
