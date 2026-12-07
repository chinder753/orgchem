import Orgchem.Molecule

namespace Orgchem
namespace ArrowPush

open Molecule

/-- Modify the element at index `idx` in a list using `f`. -/
def modifyAt {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | a :: t, 0, f => f a :: t
  | a :: t, n + 1, f => a :: modifyAt t n f

theorem modifyAt_length {α : Type} (l : List α) (i : Nat) (f : α → α) :
    (modifyAt l i f).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ n => simp [modifyAt, ih]

theorem modifyAt_map_invariant {α β : Type} (l : List α) (i : Nat) (f : α → α) (g : α → β)
    (h : ∀ x, g (f x) = g x) :
    (modifyAt l i f).map g = l.map g := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => simp [modifyAt, h]
    | succ n => simp [modifyAt, ih]

theorem modifyAt_sum_int {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (f : α → α) (g : α → Int) (δ : Int) (hδ : ∀ x, g (f x) = g x + δ) :
    ((modifyAt l i f).map g).sum = (l.map g).sum + δ := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [modifyAt, List.map_cons, List.sum_cons, hδ]
      omega
    | succ n =>
      have hn : n < t.length := by simp at hi; omega
      simp only [modifyAt, List.map_cons, List.sum_cons, ih n hn]
      omega

theorem modifyAt_sum_nat_add {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (f : α → α) (g : α → Nat) (δ : Nat) (hδ : ∀ x, g (f x) = g x + δ) :
    ((modifyAt l i f).map g).sum = (l.map g).sum + δ := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [modifyAt, List.map_cons, List.sum_cons, hδ]
      omega
    | succ n =>
      have hn : n < t.length := by simp at hi; omega
      simp only [modifyAt, List.map_cons, List.sum_cons, ih n hn]
      omega

theorem modifyAt_sum_nat_sub (l : List Atom) (i : Nat) (hi : i < l.length)
    (hpos : 0 < (l[i]'hi).lonePairs) :
    ((modifyAt l i (fun a => { a with lonePairs := a.lonePairs - 1, formalCharge := a.formalCharge + 1 })).map
      (fun a => a.lonePairs)).sum + 1 = (l.map (fun a => a.lonePairs)).sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [modifyAt, List.map_cons, List.sum_cons]
      simp only [List.getElem_cons_zero] at hpos
      omega
    | succ n =>
      have hn : n < t.length := by simp at hi; omega
      have hpos' : 0 < (t[n]'hn).lonePairs := by simpa using hpos
      simp only [modifyAt, List.map_cons, List.sum_cons]
      have hrec := ih n hn hpos'
      omega

/-- Increase bond order between `u` and `v` by 1 (creating a single bond if absent). -/
def incBond (bonds : List Bond) (u v : Nat) : Option (List Bond) :=
  match bonds with
  | [] => some [⟨u, v, .single⟩]
  | b :: bs =>
    if b.connects u v then
      match b.order.inc with
      | some ord' => some ({ b with order := ord' } :: bs)
      | none => none
    else
      (incBond bs u v).map (b :: ·)

/-- Decrease bond order between `u` and `v` by 1 (removing the bond if it was single). -/
def decBond (bonds : List Bond) (u v : Nat) : Option (List Bond) :=
  match bonds with
  | [] => none
  | b :: bs =>
    if b.connects u v then
      match b.order.dec with
      | some ord' => some ({ b with order := ord' } :: bs)
      | none => some bs
    else
      (decBond bs u v).map (b :: ·)

theorem incBond_totalBondOrder (bonds bonds' : List Bond) (u v : Nat)
    (h : incBond bonds u v = some bonds') :
    (bonds'.map (fun b => b.order.toNat)).sum = (bonds.map (fun b => b.order.toNat)).sum + 1 := by
  induction bonds generalizing bonds' with
  | nil =>
    simp only [incBond, Option.some.injEq] at h
    subst h
    rfl
  | cons b bs ih =>
    simp only [incBond] at h
    split at h
    · cases hord : b.order with
      | single =>
        simp [hord, BondOrder.inc] at h
        subst h
        simp [BondOrder.toNat, hord]
        omega
      | double =>
        simp [hord, BondOrder.inc] at h
        subst h
        simp [BondOrder.toNat, hord]
        omega
      | triple =>
        simp [hord, BondOrder.inc] at h
    · cases hrec : incBond bs u v with
      | none => simp [hrec] at h
      | some bs' =>
        simp [hrec] at h
        subst h
        simp only [List.map_cons, List.sum_cons, ih bs' hrec]
        omega

theorem decBond_totalBondOrder (bonds bonds' : List Bond) (u v : Nat)
    (h : decBond bonds u v = some bonds') :
    (bonds'.map (fun b => b.order.toNat)).sum + 1 = (bonds.map (fun b => b.order.toNat)).sum := by
  induction bonds generalizing bonds' with
  | nil => simp [decBond] at h
  | cons b bs ih =>
    simp only [decBond] at h
    split at h
    · cases hord : b.order with
      | single =>
        simp [hord, BondOrder.dec] at h
        subst h
        simp [BondOrder.toNat, hord]
        omega
      | double =>
        simp [hord, BondOrder.dec] at h
        subst h
        simp [BondOrder.toNat, hord]
        omega
      | triple =>
        simp [hord, BondOrder.dec] at h
        subst h
        simp [BondOrder.toNat, hord]
        omega
    · cases hrec : decBond bs u v with
      | none => simp [hrec] at h
      | some bs' =>
        simp [hrec] at h
        subst h
        simp only [List.map_cons, List.sum_cons]
        have := ih bs' hrec
        omega

/-! ### Primitive Curved-Arrow Electron-Pushing Operations -/

/-- **Primitive 1: Lone Pair → Bond** (`donor: → acceptor`).
Donor loses 1 lone pair (`FC + 1`), bond order `(donor, acceptor)` increases by 1,
acceptor gains 1 bonding electron share (`FC - 1`). -/
def lonePairToBond (m : Molecule) (donor acceptor : Nat) : Option Molecule :=
  if h1 : donor < m.atoms.length then
    if _h2 : acceptor < m.atoms.length then
      if donor == acceptor then none
      else if (m.atoms[donor]'h1).lonePairs == 0 then none
      else
        match incBond m.bonds donor acceptor with
        | none => none
        | some bonds' =>
          let atoms1 := modifyAt m.atoms donor fun a =>
            { a with lonePairs := a.lonePairs - 1, formalCharge := a.formalCharge + 1 }
          let atoms2 := modifyAt atoms1 acceptor fun a =>
            { a with formalCharge := a.formalCharge - 1 }
          let m' : Molecule := { atoms := atoms2, bonds := bonds' }
          if decide m'.ValidMolecule then some m' else none
    else none
  else none

/-- **Primitive 2: Bond → Lone Pair** (`src — dst → :dst`).
Bond order `(src, dst)` decreases by 1, `dst` gains 1 lone pair (`FC - 1`),
`src` loses 1 bonding electron share (`FC + 1`). -/
def bondToLonePair (m : Molecule) (src dst : Nat) : Option Molecule :=
  if _h1 : src < m.atoms.length then
    if _h2 : dst < m.atoms.length then
      if src == dst then none
      else
        match decBond m.bonds src dst with
        | none => none
        | some bonds' =>
          let atoms1 := modifyAt m.atoms src fun a =>
            { a with formalCharge := a.formalCharge + 1 }
          let atoms2 := modifyAt atoms1 dst fun a =>
            { a with lonePairs := a.lonePairs + 1, formalCharge := a.formalCharge - 1 }
          let m' : Molecule := { atoms := atoms2, bonds := bonds' }
          if decide m'.ValidMolecule then some m' else none
    else none
  else none

/-- **Primitive 3: Concerted Two-Arrow Push** (`donor: → center — leaving → :leaving`).
Covers nucleophilic addition to `C=O`, `S_N2` displacement, and acid-base proton transfer
in a single valence-preserving concerted step. -/
def concertedPush (m : Molecule) (donor center leaving : Nat) : Option Molecule :=
  if h1 : donor < m.atoms.length then
    if _h2 : center < m.atoms.length then
      if _h3 : leaving < m.atoms.length then
        if donor == center || center == leaving || donor == leaving then none
        else if (m.atoms[donor]'h1).lonePairs == 0 then none
        else
          match decBond m.bonds center leaving with
          | none => none
          | some bonds1 =>
            match incBond bonds1 donor center with
            | none => none
            | some bonds2 =>
              let atoms1 := modifyAt m.atoms donor fun a =>
                { a with lonePairs := a.lonePairs - 1, formalCharge := a.formalCharge + 1 }
              let atoms2 := modifyAt atoms1 leaving fun a =>
                { a with lonePairs := a.lonePairs + 1, formalCharge := a.formalCharge - 1 }
              let m' : Molecule := { atoms := atoms2, bonds := bonds2 }
              if decide m'.ValidMolecule then some m' else none
      else none
    else none
  else none

/-! ### Elementary Step & Multi-Step Mechanism Relations -/

/-- A single legally verified curved-arrow step between molecular states. -/
inductive ArrowStep : Molecule → Molecule → Prop where
  | lonePairToBond {m m' : Molecule} (donor acceptor : Nat)
      (h : lonePairToBond m donor acceptor = some m') : ArrowStep m m'
  | bondToLonePair {m m' : Molecule} (src dst : Nat)
      (h : bondToLonePair m src dst = some m') : ArrowStep m m'
  | concertedPush {m m' : Molecule} (donor center leaving : Nat)
      (h : concertedPush m donor center leaving = some m') : ArrowStep m m'

/-- A multi-step reaction mechanism (reflexive-transitive closure of `ArrowStep`). -/
inductive Mechanism : Molecule → Molecule → Prop where
  | refl (m : Molecule) : Mechanism m m
  | step {m₁ m₂ m₃ : Molecule} (h : ArrowStep m₁ m₂) (rest : Mechanism m₂ m₃) : Mechanism m₁ m₃

/-! ### Conservation & Validity Preservation Theorems -/

theorem lonePairToBond_preserves_elements {m m' : Molecule} {d a : Nat}
    (h : lonePairToBond m d a = some m') :
    m'.atoms.map (·.elem) = m.atoms.map (·.elem) := by
  unfold lonePairToBond at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  dsimp only
  rw [modifyAt_map_invariant]
  · rw [modifyAt_map_invariant]
    intro _; rfl
  · intro _; rfl

theorem bondToLonePair_preserves_elements {m m' : Molecule} {s d : Nat}
    (h : bondToLonePair m s d = some m') :
    m'.atoms.map (·.elem) = m.atoms.map (·.elem) := by
  unfold bondToLonePair at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  dsimp only
  rw [modifyAt_map_invariant]
  · rw [modifyAt_map_invariant]
    intro _; rfl
  · intro _; rfl

theorem concertedPush_preserves_elements {m m' : Molecule} {d c l : Nat}
    (h : concertedPush m d c l = some m') :
    m'.atoms.map (·.elem) = m.atoms.map (·.elem) := by
  unfold concertedPush at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  dsimp only
  rw [modifyAt_map_invariant]
  · rw [modifyAt_map_invariant]
    intro _; rfl
  · intro _; rfl

theorem lonePairToBond_preserves_netCharge {m m' : Molecule} {d a : Nat}
    (h : lonePairToBond m d a = some m') :
    m'.netCharge = m.netCharge := by
  unfold lonePairToBond at h
  split at h <;> try contradiction
  next hd =>
  split at h <;> try contradiction
  next ha =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  unfold Molecule.netCharge
  dsimp only
  have ha' : a < (modifyAt m.atoms d fun x => { x with lonePairs := x.lonePairs - 1, formalCharge := x.formalCharge + 1 }).length := by
    rw [modifyAt_length]; exact ha
  rw [modifyAt_sum_int _ a ha' _ (·.formalCharge) (-1) (fun x => by dsimp; omega)]
  rw [modifyAt_sum_int _ d hd _ (·.formalCharge) 1 (fun _ => rfl)]
  omega

theorem bondToLonePair_preserves_netCharge {m m' : Molecule} {s d : Nat}
    (h : bondToLonePair m s d = some m') :
    m'.netCharge = m.netCharge := by
  unfold bondToLonePair at h
  split at h <;> try contradiction
  next hs =>
  split at h <;> try contradiction
  next hd =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  unfold Molecule.netCharge
  dsimp only
  have hd' : d < (modifyAt m.atoms s fun x => { x with formalCharge := x.formalCharge + 1 }).length := by
    rw [modifyAt_length]; exact hd
  rw [modifyAt_sum_int _ d hd' _ (·.formalCharge) (-1) (fun x => by dsimp; omega)]
  rw [modifyAt_sum_int _ s hs _ (·.formalCharge) 1 (fun _ => rfl)]
  omega

theorem concertedPush_preserves_netCharge {m m' : Molecule} {d c l : Nat}
    (h : concertedPush m d c l = some m') :
    m'.netCharge = m.netCharge := by
  unfold concertedPush at h
  split at h <;> try contradiction
  next hd =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hl =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  unfold Molecule.netCharge
  dsimp only
  have hl' : l < (modifyAt m.atoms d fun x => { x with lonePairs := x.lonePairs - 1, formalCharge := x.formalCharge + 1 }).length := by
    rw [modifyAt_length]; exact hl
  rw [modifyAt_sum_int _ l hl' _ (·.formalCharge) (-1) (fun x => by dsimp; omega)]
  rw [modifyAt_sum_int _ d hd _ (·.formalCharge) 1 (fun _ => rfl)]
  omega

theorem lonePairToBond_preserves_totalElectrons {m m' : Molecule} {d a : Nat}
    (h : lonePairToBond m d a = some m') :
    m'.totalElectrons = m.totalElectrons := by
  unfold lonePairToBond at h
  split at h <;> try contradiction
  next hd =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hpos =>
  split at h <;> try contradiction
  next bonds' hinc =>
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  unfold Molecule.totalElectrons Molecule.totalLonePairs Molecule.totalBondOrder
  dsimp only
  have hpos' : 0 < (m.atoms[d]'hd).lonePairs := by
    simp only [beq_iff_eq] at hpos
    omega
  have hlp1 :
      ((modifyAt (modifyAt m.atoms d fun x => { x with lonePairs := x.lonePairs - 1, formalCharge := x.formalCharge + 1 })
        a fun x => { x with formalCharge := x.formalCharge - 1 }).map (·.lonePairs)).sum =
      ((modifyAt m.atoms d fun x => { x with lonePairs := x.lonePairs - 1, formalCharge := x.formalCharge + 1 }).map
        (·.lonePairs)).sum := by
    rw [modifyAt_map_invariant]
    intro _; rfl
  have hlp2 := modifyAt_sum_nat_sub m.atoms d hd hpos'
  have hbo := incBond_totalBondOrder m.bonds bonds' d a hinc
  omega

theorem bondToLonePair_preserves_totalElectrons {m m' : Molecule} {s d : Nat}
    (h : bondToLonePair m s d = some m') :
    m'.totalElectrons = m.totalElectrons := by
  unfold bondToLonePair at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hd =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  next bonds' hdec =>
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  unfold Molecule.totalElectrons Molecule.totalLonePairs Molecule.totalBondOrder
  dsimp only
  have hd' : d < (modifyAt m.atoms s fun x => { x with formalCharge := x.formalCharge + 1 }).length := by
    rw [modifyAt_length]; exact hd
  have hlp1 := modifyAt_sum_nat_add _ d hd'
    (fun x => { x with lonePairs := x.lonePairs + 1, formalCharge := x.formalCharge - 1 })
    (·.lonePairs) 1 (fun _ => rfl)
  have hlp2 :
      ((modifyAt m.atoms s fun x => { x with formalCharge := x.formalCharge + 1 }).map (·.lonePairs)).sum =
      (m.atoms.map (·.lonePairs)).sum := by
    rw [modifyAt_map_invariant]
    intro _; rfl
  have hbo := decBond_totalBondOrder m.bonds bonds' s d hdec
  omega

theorem concertedPush_preserves_totalElectrons {m m' : Molecule} {d c l : Nat}
    (h : concertedPush m d c l = some m') :
    m'.totalElectrons = m.totalElectrons := by
  unfold concertedPush at h
  split at h <;> try contradiction
  next hd =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hl =>
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hpos =>
  split at h <;> try contradiction
  next bonds1 hdec =>
  split at h <;> try contradiction
  next bonds2 hinc =>
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.some.injEq] at h
  subst h
  unfold Molecule.totalElectrons Molecule.totalLonePairs Molecule.totalBondOrder
  dsimp only
  have hpos' : 0 < (m.atoms[d]'hd).lonePairs := by
    simp only [beq_iff_eq] at hpos
    omega
  have hl' : l < (modifyAt m.atoms d fun x => { x with lonePairs := x.lonePairs - 1, formalCharge := x.formalCharge + 1 }).length := by
    rw [modifyAt_length]; exact hl
  have hlp1 := modifyAt_sum_nat_add _ l hl'
    (fun x => { x with lonePairs := x.lonePairs + 1, formalCharge := x.formalCharge - 1 })
    (·.lonePairs) 1 (fun _ => rfl)
  have hlp2 := modifyAt_sum_nat_sub m.atoms d hd hpos'
  have hbo1 := decBond_totalBondOrder m.bonds bonds1 c l hdec
  have hbo2 := incBond_totalBondOrder bonds1 bonds2 d c hinc
  omega

theorem lonePairToBond_valid {m m' : Molecule} {d a : Nat}
    (h : lonePairToBond m d a = some m') : m'.ValidMolecule := by
  unfold lonePairToBond at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  next hvalid =>
  simp only [Option.some.injEq] at h
  subst h
  exact of_decide_eq_true hvalid

theorem bondToLonePair_valid {m m' : Molecule} {s d : Nat}
    (h : bondToLonePair m s d = some m') : m'.ValidMolecule := by
  unfold bondToLonePair at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  next hvalid =>
  simp only [Option.some.injEq] at h
  subst h
  exact of_decide_eq_true hvalid

theorem concertedPush_valid {m m' : Molecule} {d c l : Nat}
    (h : concertedPush m d c l = some m') : m'.ValidMolecule := by
  unfold concertedPush at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  next hvalid =>
  simp only [Option.some.injEq] at h
  subst h
  exact of_decide_eq_true hvalid

/-- **Single-step Conservation & Validity Preservation** for `ArrowStep`. -/
theorem ArrowStep.preserves_elements {m m' : Molecule} (h : ArrowStep m m') :
    m'.atoms.map (·.elem) = m.atoms.map (·.elem) := by
  cases h with
  | lonePairToBond _ _ hs => exact lonePairToBond_preserves_elements hs
  | bondToLonePair _ _ hs => exact bondToLonePair_preserves_elements hs
  | concertedPush _ _ _ hs => exact concertedPush_preserves_elements hs

theorem ArrowStep.preserves_netCharge {m m' : Molecule} (h : ArrowStep m m') :
    m'.netCharge = m.netCharge := by
  cases h with
  | lonePairToBond _ _ hs => exact lonePairToBond_preserves_netCharge hs
  | bondToLonePair _ _ hs => exact bondToLonePair_preserves_netCharge hs
  | concertedPush _ _ _ hs => exact concertedPush_preserves_netCharge hs

theorem ArrowStep.preserves_totalElectrons {m m' : Molecule} (h : ArrowStep m m') :
    m'.totalElectrons = m.totalElectrons := by
  cases h with
  | lonePairToBond _ _ hs => exact lonePairToBond_preserves_totalElectrons hs
  | bondToLonePair _ _ hs => exact bondToLonePair_preserves_totalElectrons hs
  | concertedPush _ _ _ hs => exact concertedPush_preserves_totalElectrons hs

theorem ArrowStep.valid_target {m m' : Molecule} (h : ArrowStep m m') :
    m'.ValidMolecule := by
  cases h with
  | lonePairToBond _ _ hs => exact lonePairToBond_valid hs
  | bondToLonePair _ _ hs => exact bondToLonePair_valid hs
  | concertedPush _ _ _ hs => exact concertedPush_valid hs

/-- **Multi-step Preservation Theorems** for arbitrary `Mechanism` sequences. -/
theorem Mechanism.preserves_elements {m m' : Molecule} (h : Mechanism m m') :
    m'.atoms.map (·.elem) = m.atoms.map (·.elem) := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact ih.trans hs.preserves_elements

theorem Mechanism.preserves_netCharge {m m' : Molecule} (h : Mechanism m m') :
    m'.netCharge = m.netCharge := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact ih.trans hs.preserves_netCharge

theorem Mechanism.preserves_totalElectrons {m m' : Molecule} (h : Mechanism m m') :
    m'.totalElectrons = m.totalElectrons := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact ih.trans hs.preserves_totalElectrons

theorem Mechanism.preserves_valid {m m' : Molecule} (h : Mechanism m m') (hm : m.ValidMolecule) :
    m'.ValidMolecule := by
  induction h with
  | refl _ => exact hm
  | step hs _ ih => exact ih hs.valid_target

end ArrowPush
end Orgchem
