namespace Orgchem
namespace Stereochem

/-- Absolute tetrahedral stereochemical orientation (`R` / `S`). -/
inductive Orientation where
  | R
  | S
  deriving DecidableEq, Repr

namespace Orientation

/-- Invert tetrahedral orientation (Walden inversion). -/
def flip : Orientation → Orientation
  | .R => .S
  | .S => .R

@[simp] theorem flip_flip (o : Orientation) : o.flip.flip = o := by
  cases o <;> rfl

theorem flip_ne (o : Orientation) : o.flip ≠ o := by
  cases o <;> decide

end Orientation

/-- Alkene double-bond stereochemical configuration (`E` / `Z`). -/
inductive EZConfig where
  | E
  | Z
  deriving DecidableEq, Repr

namespace EZConfig

def flip : EZConfig → EZConfig
  | .E => .Z
  | .Z => .E

@[simp] theorem flip_flip (c : EZConfig) : c.flip.flip = c := by
  cases c <;> rfl

end EZConfig

/-! ### $S_4$ Permutation-Parity & CIP Orientation Model -/

/-- Number of ascending-index inversions (`i < j` with `w i < w j`) in a 4-tuple of priorities.
When ligands are ordered in decreasing priority (`w 0 > w 1 > w 2 > w 3`), the inversion count is `0` (`R`).
Any odd permutation of the 4 tetrahedral vertices flips parity (`0 ↔ 1 mod 2`), switching `R ↔ S`. -/
def descInversions4 (w : Fin 4 → Nat) : Nat :=
  (if w 0 < w 1 then 1 else 0) +
  (if w 0 < w 2 then 1 else 0) +
  (if w 0 < w 3 then 1 else 0) +
  (if w 1 < w 2 then 1 else 0) +
  (if w 1 < w 3 then 1 else 0) +
  (if w 2 < w 3 then 1 else 0)

/-- Transpose tetrahedral positions `i` and `j` in a 4-ligand assignment (`S_4` transposition). -/
def swap4 {α : Type} (i j : Fin 4) (f : Fin 4 → α) : Fin 4 → α :=
  fun k => if k == i then f j else if k == j then f i else f k

@[simp] theorem swap4_swap4 {α : Type} (i j : Fin 4) (f : Fin 4 → α) :
    swap4 i j (swap4 i j f) = f := by
  funext k
  simp only [swap4, beq_iff_eq]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; simp
  · subst hki
    have hji : j ≠ k := Ne.symm hkj
    simp [hji]
  · subst hkj
    have hik : i ≠ k := Ne.symm hki
    simp [hki]
  · simp [hki, hkj]

theorem swap4_comm {α : Type} (i j : Fin 4) (f : Fin 4 → α) :
    swap4 i j f = swap4 j i f := by
  funext k
  simp only [swap4, beq_iff_eq]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; simp
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

private theorem inv_pair_sum {a b : Nat} (h : a ≠ b) :
    (if a < b then 1 else 0) + (if b < a then 1 else 0) = 1 := by
  by_cases hab : a < b <;> by_cases hba : b < a <;> simp [hab, hba] <;> omega

private theorem descInversions4_swap01 (w : Fin 4 → Nat) (h : w 0 ≠ w 1) :
    descInversions4 (swap4 0 1 w) % 2 ≠ descInversions4 w % 2 := by
  change ((if w 1 < w 0 then 1 else 0) + (if w 1 < w 2 then 1 else 0) +
    (if w 1 < w 3 then 1 else 0) + (if w 0 < w 2 then 1 else 0) +
    (if w 0 < w 3 then 1 else 0) + (if w 2 < w 3 then 1 else 0)) % 2 ≠
    descInversions4 w % 2
  unfold descInversions4
  have a01 := inv_pair_sum h
  omega

private theorem descInversions4_swap02 (w : Fin 4 → Nat)
    (h01 : w 0 ≠ w 1) (h02 : w 0 ≠ w 2) (h12 : w 1 ≠ w 2) :
    descInversions4 (swap4 0 2 w) % 2 ≠ descInversions4 w % 2 := by
  change ((if w 2 < w 1 then 1 else 0) + (if w 2 < w 0 then 1 else 0) +
    (if w 2 < w 3 then 1 else 0) + (if w 1 < w 0 then 1 else 0) +
    (if w 1 < w 3 then 1 else 0) + (if w 0 < w 3 then 1 else 0)) % 2 ≠
    descInversions4 w % 2
  unfold descInversions4
  have a01 := inv_pair_sum h01
  have a02 := inv_pair_sum h02
  have a12 := inv_pair_sum h12
  omega

private theorem descInversions4_swap03 (w : Fin 4 → Nat)
    (h01 : w 0 ≠ w 1) (h02 : w 0 ≠ w 2) (h03 : w 0 ≠ w 3)
    (h13 : w 1 ≠ w 3) (h23 : w 2 ≠ w 3) :
    descInversions4 (swap4 0 3 w) % 2 ≠ descInversions4 w % 2 := by
  change ((if w 3 < w 1 then 1 else 0) + (if w 3 < w 2 then 1 else 0) +
    (if w 3 < w 0 then 1 else 0) + (if w 1 < w 2 then 1 else 0) +
    (if w 1 < w 0 then 1 else 0) + (if w 2 < w 0 then 1 else 0)) % 2 ≠
    descInversions4 w % 2
  unfold descInversions4
  have a01 := inv_pair_sum h01
  have a02 := inv_pair_sum h02
  have a03 := inv_pair_sum h03
  have a13 := inv_pair_sum h13
  have a23 := inv_pair_sum h23
  omega

private theorem descInversions4_swap12 (w : Fin 4 → Nat) (h : w 1 ≠ w 2) :
    descInversions4 (swap4 1 2 w) % 2 ≠ descInversions4 w % 2 := by
  change ((if w 0 < w 2 then 1 else 0) + (if w 0 < w 1 then 1 else 0) +
    (if w 0 < w 3 then 1 else 0) + (if w 2 < w 1 then 1 else 0) +
    (if w 2 < w 3 then 1 else 0) + (if w 1 < w 3 then 1 else 0)) % 2 ≠
    descInversions4 w % 2
  unfold descInversions4
  have a12 := inv_pair_sum h
  omega

private theorem descInversions4_swap13 (w : Fin 4 → Nat)
    (h12 : w 1 ≠ w 2) (h13 : w 1 ≠ w 3) (h23 : w 2 ≠ w 3) :
    descInversions4 (swap4 1 3 w) % 2 ≠ descInversions4 w % 2 := by
  change ((if w 0 < w 3 then 1 else 0) + (if w 0 < w 2 then 1 else 0) +
    (if w 0 < w 1 then 1 else 0) + (if w 3 < w 2 then 1 else 0) +
    (if w 3 < w 1 then 1 else 0) + (if w 2 < w 1 then 1 else 0)) % 2 ≠
    descInversions4 w % 2
  unfold descInversions4
  have a12 := inv_pair_sum h12
  have a13 := inv_pair_sum h13
  have a23 := inv_pair_sum h23
  omega

private theorem descInversions4_swap23 (w : Fin 4 → Nat) (h : w 2 ≠ w 3) :
    descInversions4 (swap4 2 3 w) % 2 ≠ descInversions4 w % 2 := by
  change ((if w 0 < w 1 then 1 else 0) + (if w 0 < w 3 then 1 else 0) +
    (if w 0 < w 2 then 1 else 0) + (if w 1 < w 3 then 1 else 0) +
    (if w 1 < w 2 then 1 else 0) + (if w 3 < w 2 then 1 else 0)) % 2 ≠
    descInversions4 w % 2
  unfold descInversions4
  have a23 := inv_pair_sum h
  omega

/-- Every transposition `(i, j)` in `S_4` strictly flips the inversion parity
of any 4 pairwise-distinct priority sequence `w`. -/
theorem descInversions4_swap_parity (w : Fin 4 → Nat)
    (hDist : ∀ a b : Fin 4, a ≠ b → w a ≠ w b) (i j : Fin 4) (hij : i ≠ j) :
    descInversions4 (swap4 i j w) % 2 ≠ descInversions4 w % 2 := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 => exact descInversions4_swap01 w (hDist 0 1 (by decide))
  | 1, 0 => rw [swap4_comm]; exact descInversions4_swap01 w (hDist 0 1 (by decide))
  | 0, 2 => exact descInversions4_swap02 w (hDist 0 1 (by decide)) (hDist 0 2 (by decide)) (hDist 1 2 (by decide))
  | 2, 0 => rw [swap4_comm]; exact descInversions4_swap02 w (hDist 0 1 (by decide)) (hDist 0 2 (by decide)) (hDist 1 2 (by decide))
  | 0, 3 => exact descInversions4_swap03 w (hDist 0 1 (by decide)) (hDist 0 2 (by decide)) (hDist 0 3 (by decide)) (hDist 1 3 (by decide)) (hDist 2 3 (by decide))
  | 3, 0 => rw [swap4_comm]; exact descInversions4_swap03 w (hDist 0 1 (by decide)) (hDist 0 2 (by decide)) (hDist 0 3 (by decide)) (hDist 1 3 (by decide)) (hDist 2 3 (by decide))
  | 1, 2 => exact descInversions4_swap12 w (hDist 1 2 (by decide))
  | 2, 1 => rw [swap4_comm]; exact descInversions4_swap12 w (hDist 1 2 (by decide))
  | 1, 3 => exact descInversions4_swap13 w (hDist 1 2 (by decide)) (hDist 1 3 (by decide)) (hDist 2 3 (by decide))
  | 3, 1 => rw [swap4_comm]; exact descInversions4_swap13 w (hDist 1 2 (by decide)) (hDist 1 3 (by decide)) (hDist 2 3 (by decide))
  | 2, 3 => exact descInversions4_swap23 w (hDist 2 3 (by decide))
  | 3, 2 => rw [swap4_comm]; exact descInversions4_swap23 w (hDist 2 3 (by decide))
  | _ + 4, _ => omega
  | _, _ + 4 => omega

/-- Derive absolute `R`/`S` configuration from a ligand priority map `priority : α → Nat`
and tetrahedral ligand assignment `ligands : Fin 4 → α` via $S_4$ inversion parity. -/
def cipConfig {α : Type} (priority : α → Nat) (ligands : Fin 4 → α) : Orientation :=
  if descInversions4 (fun i => priority (ligands i)) % 2 == 0 then .R else .S

/-- Two spectator slots transposed when aligning a tetrahedral center after umbrella inversion
at `leavingPos`: flipping the tetrahedral umbrella reverses handedness (`SO(3)` rotation + 1 spectator swap). -/
def spectatorSwapPair : Fin 4 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (2, 3)
  | ⟨1, _⟩ => (2, 3)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, 1)

theorem spectatorSwapPair_ne (pos : Fin 4) :
    (spectatorSwapPair pos).1 ≠ (spectatorSwapPair pos).2 := by
  rcases pos with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | 3 => intro h; cases h
  | _ + 4 => omega

/-- Physical $S_N2$ backside attack at `leavingPos`:
substitutes the leaving group at `leavingPos` with `newNucleophile` and performs
tetrahedral umbrella inversion (an odd permutation on the 3 remaining spectator vertices).
Notice `cipConfig` is NOT updated manually — it emerges from the permuted ligands! -/
def backsideAttack {α : Type} (ligands : Fin 4 → α) (newNucleophile : α)
    (leavingPos : Fin 4) : Fin 4 → α :=
  let replaced := fun i => if i == leavingPos then newNucleophile else ligands i
  let pair := spectatorSwapPair leavingPos
  swap4 pair.1 pair.2 replaced

/-- Iterated sequence of backside-attack $S_N2$ steps `(nucleophile, leavingPosition)`. -/
def iteratedBacksideAttack {α : Type} (ligands : Fin 4 → α) (steps : List (α × Fin 4)) :
    Fin 4 → α :=
  steps.foldl (fun acc (nu, pos) => backsideAttack acc nu pos) ligands

private theorem swap4_spectator_replace {α : Type} (f : Fin 4 → α) (nu : α) (pos : Fin 4) :
    swap4 (spectatorSwapPair pos).1 (spectatorSwapPair pos).2
      (fun i => if i == pos then nu else f i) =
    (fun i => if i == pos then nu else
      swap4 (spectatorSwapPair pos).1 (spectatorSwapPair pos).2 f i) := by
  funext k
  rcases pos with ⟨p, hp⟩
  rcases k with ⟨k, hk⟩
  match p, k with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | _ + 4, _ => omega
  | _, _ + 4 => omega

/-- **Physical Double-Inversion Geometry Theorem (NGP)**:
Two consecutive $S_N2$ backside attacks at the same site `pos` literally restore the exact
3D spectator positions of all non-leaving substituents, independent of any priority function. -/
theorem double_backsideAttack_same_site {α : Type} (ligands : Fin 4 → α)
    (nu₁ nu₂ : α) (pos : Fin 4) :
    backsideAttack (backsideAttack ligands nu₁ pos) nu₂ pos =
      (fun i => if i == pos then nu₂ else ligands i) := by
  unfold backsideAttack
  rw [swap4_spectator_replace]
  funext k
  rcases pos with ⟨p, hp⟩
  rcases k with ⟨k, hk⟩
  match p, k with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private theorem ite01_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Nat) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hnq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hnq]

private theorem descInversions4_eq_of_order_equiv (u v : Fin 4 → Nat) (pos : Fin 4)
    (hEq : ∀ i : Fin 4, i ≠ pos → v i = u i)
    (hLt1 : ∀ i : Fin 4, i ≠ pos → (v pos < v i ↔ u pos < u i))
    (hLt2 : ∀ i : Fin 4, i ≠ pos → (v i < v pos ↔ u i < u pos)) :
    descInversions4 v = descInversions4 u := by
  rcases pos with ⟨p, hp⟩
  match p with
  | 0 =>
    have h0 : (⟨0, hp⟩ : Fin 4) = 0 := rfl
    have n1 : (1 : Fin 4) ≠ ⟨0, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n2 : (2 : Fin 4) ≠ ⟨0, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n3 : (3 : Fin 4) ≠ ⟨0, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have e1 := hEq 1 n1; have e2 := hEq 2 n2; have e3 := hEq 3 n3
    have c01 := ite01_congr (by simpa only [h0] using hLt1 1 n1)
    have c02 := ite01_congr (by simpa only [h0] using hLt1 2 n2)
    have c03 := ite01_congr (by simpa only [h0] using hLt1 3 n3)
    have c12 : (if v 1 < v 2 then (1 : Nat) else 0) = (if u 1 < u 2 then 1 else 0) :=
      ite01_congr (by rw [e1, e2])
    have c13 : (if v 1 < v 3 then (1 : Nat) else 0) = (if u 1 < u 3 then 1 else 0) :=
      ite01_congr (by rw [e1, e3])
    have c23 : (if v 2 < v 3 then (1 : Nat) else 0) = (if u 2 < u 3 then 1 else 0) :=
      ite01_congr (by rw [e2, e3])
    unfold descInversions4
    rw [c01, c02, c03, c12, c13, c23]
  | 1 =>
    have h1 : (⟨1, hp⟩ : Fin 4) = 1 := rfl
    have n0 : (0 : Fin 4) ≠ ⟨1, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n2 : (2 : Fin 4) ≠ ⟨1, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n3 : (3 : Fin 4) ≠ ⟨1, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have e0 := hEq 0 n0; have e2 := hEq 2 n2; have e3 := hEq 3 n3
    have c01 := ite01_congr (by simpa only [h1] using hLt2 0 n0)
    have c02 : (if v 0 < v 2 then (1 : Nat) else 0) = (if u 0 < u 2 then 1 else 0) :=
      ite01_congr (by rw [e0, e2])
    have c03 : (if v 0 < v 3 then (1 : Nat) else 0) = (if u 0 < u 3 then 1 else 0) :=
      ite01_congr (by rw [e0, e3])
    have c12 := ite01_congr (by simpa only [h1] using hLt1 2 n2)
    have c13 := ite01_congr (by simpa only [h1] using hLt1 3 n3)
    have c23 : (if v 2 < v 3 then (1 : Nat) else 0) = (if u 2 < u 3 then 1 else 0) :=
      ite01_congr (by rw [e2, e3])
    unfold descInversions4
    rw [c01, c02, c03, c12, c13, c23]
  | 2 =>
    have h2 : (⟨2, hp⟩ : Fin 4) = 2 := rfl
    have n0 : (0 : Fin 4) ≠ ⟨2, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n1 : (1 : Fin 4) ≠ ⟨2, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n3 : (3 : Fin 4) ≠ ⟨2, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have e0 := hEq 0 n0; have e1 := hEq 1 n1; have e3 := hEq 3 n3
    have c01 : (if v 0 < v 1 then (1 : Nat) else 0) = (if u 0 < u 1 then 1 else 0) :=
      ite01_congr (by rw [e0, e1])
    have c02 := ite01_congr (by simpa only [h2] using hLt2 0 n0)
    have c03 : (if v 0 < v 3 then (1 : Nat) else 0) = (if u 0 < u 3 then 1 else 0) :=
      ite01_congr (by rw [e0, e3])
    have c12 := ite01_congr (by simpa only [h2] using hLt2 1 n1)
    have c13 : (if v 1 < v 3 then (1 : Nat) else 0) = (if u 1 < u 3 then 1 else 0) :=
      ite01_congr (by rw [e1, e3])
    have c23 := ite01_congr (by simpa only [h2] using hLt1 3 n3)
    unfold descInversions4
    rw [c01, c02, c03, c12, c13, c23]
  | 3 =>
    have h3 : (⟨3, hp⟩ : Fin 4) = 3 := rfl
    have n0 : (0 : Fin 4) ≠ ⟨3, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n1 : (1 : Fin 4) ≠ ⟨3, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have n2 : (2 : Fin 4) ≠ ⟨3, hp⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have e0 := hEq 0 n0; have e1 := hEq 1 n1; have e2 := hEq 2 n2
    have c01 : (if v 0 < v 1 then (1 : Nat) else 0) = (if u 0 < u 1 then 1 else 0) :=
      ite01_congr (by rw [e0, e1])
    have c02 : (if v 0 < v 2 then (1 : Nat) else 0) = (if u 0 < u 2 then 1 else 0) :=
      ite01_congr (by rw [e0, e2])
    have c03 := ite01_congr (by simpa only [h3] using hLt2 0 n0)
    have c12 : (if v 1 < v 2 then (1 : Nat) else 0) = (if u 1 < u 2 then 1 else 0) :=
      ite01_congr (by rw [e1, e2])
    have c13 := ite01_congr (by simpa only [h3] using hLt2 1 n1)
    have c23 := ite01_congr (by simpa only [h3] using hLt2 2 n2)
    unfold descInversions4
    rw [c01, c02, c03, c12, c13, c23]
  | _ + 4 => omega

/-- **Walden Inversion Theorem (Derived from $S_4$ Permutation Parity)**:
Whenever the four substituents on a tetrahedral center have pairwise distinct CIP priorities and
`newNucleophile` preserves relative CIP ranking against all 3 spectator groups, physical
`backsideAttack` necessarily flips `cipConfig priority` (`R ↔ S`). -/
theorem backsideAttack_inverts_cipConfig {α : Type} (priority : α → Nat)
    (ligands : Fin 4 → α) (newNucleophile : α) (pos : Fin 4)
    (hDist : ∀ a b : Fin 4, a ≠ b → priority (ligands a) ≠ priority (ligands b))
    (hOrder : ∀ i : Fin 4, i ≠ pos →
      priority newNucleophile ≠ priority (ligands i) ∧
      (priority newNucleophile < priority (ligands i) ↔
        priority (ligands pos) < priority (ligands i))) :
    cipConfig priority (backsideAttack ligands newNucleophile pos) =
      (cipConfig priority ligands).flip := by
  let u : Fin 4 → Nat := fun i => priority (ligands i)
  let replaced : Fin 4 → α := fun i => if i == pos then newNucleophile else ligands i
  let v : Fin 4 → Nat := fun i => priority (replaced i)
  have hvEq : ∀ i : Fin 4, i ≠ pos → v i = u i := by
    intro i hi
    simp [v, u, replaced, hi]
  have hvPos : v pos = priority newNucleophile := by
    simp [v, replaced]
  have hvLt1 : ∀ i : Fin 4, i ≠ pos → (v pos < v i ↔ u pos < u i) := by
    intro i hi
    rw [hvPos, hvEq i hi]
    exact (hOrder i hi).2
  have hvLt2 : ∀ i : Fin 4, i ≠ pos → (v i < v pos ↔ u i < u pos) := by
    intro i hi
    rw [hvPos, hvEq i hi]
    dsimp only [u]
    have hne1 := (hOrder i hi).1
    have hne2 := hDist i pos hi
    have hiff := (hOrder i hi).2
    constructor <;> intro hlt <;> omega
  have hInvEq : descInversions4 v = descInversions4 u :=
    descInversions4_eq_of_order_equiv u v pos hvEq hvLt1 hvLt2
  have hvDist : ∀ a b : Fin 4, a ≠ b → v a ≠ v b := by
    intro a b hab
    by_cases ha : a = pos
    · subst ha
      rw [hvPos, hvEq b (Ne.symm hab)]
      exact (hOrder b (Ne.symm hab)).1
    · by_cases hb : b = pos
      · subst hb
        rw [hvPos, hvEq a ha]
        exact (hOrder a ha).1.symm
      · rw [hvEq a ha, hvEq b hb]
        exact hDist a b hab
  have hPerm : (fun i => priority (backsideAttack ligands newNucleophile pos i)) =
      swap4 (spectatorSwapPair pos).1 (spectatorSwapPair pos).2 v := by
    funext i
    simp only [backsideAttack, swap4, v, replaced]
    by_cases h1 : (i == (spectatorSwapPair pos).1) = true <;>
      by_cases h2 : (i == (spectatorSwapPair pos).2) = true <;>
      simp [h1, h2]
  have hPar := descInversions4_swap_parity v hvDist
    (spectatorSwapPair pos).1 (spectatorSwapPair pos).2 (spectatorSwapPair_ne pos)
  unfold cipConfig
  rw [hPerm]
  change (if descInversions4 (swap4 (spectatorSwapPair pos).1 (spectatorSwapPair pos).2 v) % 2 == 0 then Orientation.R else Orientation.S) =
    (if descInversions4 u % 2 == 0 then Orientation.R else Orientation.S).flip
  rw [← hInvEq]
  have hm1 : descInversions4 (swap4 (spectatorSwapPair pos).1 (spectatorSwapPair pos).2 v) % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  have hm2 : descInversions4 v % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hA : descInversions4 (swap4 (spectatorSwapPair pos).1 (spectatorSwapPair pos).2 v) % 2 with
  | zero =>
    cases hB : descInversions4 v % 2 with
    | zero => exact absurd (hA.trans hB.symm) hPar
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rfl
  | succ k1 =>
    have hk1 : k1 = 0 := by omega
    subst hk1
    cases hB : descInversions4 v % 2 with
    | zero => rfl
    | succ k2 =>
      have hk2 : k2 = 0 := by omega
      subst hk2
      exact absurd (hA.trans hB.symm) hPar

/-- **NGP Double-Inversion Retention Theorem (Derived from Geometry + CIP)**:
Two consecutive backside attacks at the same site `pos` return the exact same `cipConfig`
whenever the final nucleophile `nu₂` preserves relative CIP ranking against the spectators. -/
theorem double_backsideAttack_retains_cipConfig {α : Type} (priority : α → Nat)
    (ligands : Fin 4 → α) (nu₁ nu₂ : α) (pos : Fin 4)
    (hDist : ∀ a b : Fin 4, a ≠ b → priority (ligands a) ≠ priority (ligands b))
    (hOrder : ∀ i : Fin 4, i ≠ pos →
      priority nu₂ ≠ priority (ligands i) ∧
      (priority nu₂ < priority (ligands i) ↔ priority (ligands pos) < priority (ligands i))) :
    cipConfig priority (backsideAttack (backsideAttack ligands nu₁ pos) nu₂ pos) =
      cipConfig priority ligands := by
  rw [double_backsideAttack_same_site]
  unfold cipConfig
  have hInv : descInversions4 (fun i => priority (if i == pos then nu₂ else ligands i)) =
      descInversions4 (fun i => priority (ligands i)) := by
    apply descInversions4_eq_of_order_equiv (fun i => priority (ligands i))
      (fun i => priority (if i == pos then nu₂ else ligands i)) pos
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]; exact (hOrder i hi).2
    · intro i hi
      simp only [beq_iff_eq, hi, ↓reduceIte]
      have hne1 := (hOrder i hi).1
      have hne2 := hDist i pos hi
      have hiff := (hOrder i hi).2
      constructor <;> intro hlt <;> omega
  rw [hInv]

/-! ### Concrete Chiral Center Example: `(R)-CHBrClF` & Priority-Inversion Subtlety -/

/-- Representative atomic-number / CIP rank table for common ligands. -/
def ligandPriority : String → Nat
  | "I"   => 53
  | "Br"  => 35
  | "Cl"  => 17
  | "SH"  => 16
  | "F"   => 9
  | "OH"  => 8
  | "N3"  => 7
  | "OAc" => 8
  | "H"   => 1
  | _     => 0

/-- `(R)`-bromochlorofluoromethane center with `Br` at position `0`. -/
def chiralCHBrClF : Fin 4 → String
  | 0 => "Br"
  | 1 => "Cl"
  | 2 => "F"
  | 3 => "H"

theorem chiralCHBrClF_is_R : cipConfig ligandPriority chiralCHBrClF = .R := by decide

/-- Classic $S_N2$ with iodide (`I⁻`, priority `53 > 35 > 17 > 9 > 1`):
relative CIP ranking is preserved, so Walden inversion gives `(S)-CHIClF`. -/
theorem single_sn2_iodide_inverts_to_S :
    cipConfig ligandPriority (backsideAttack chiralCHBrClF "I" 0) = .S := by decide

/-- Subtle textbook case — $S_N2$ with thiolate (`SH⁻`, priority `16 < Cl(17)`):
even though the center undergoes genuine physical umbrella inversion (`backsideAttack`),
the substituent priority rank changes (`Cl > SH > F > H`), so the CIP label remains `(R)`! -/
theorem single_sn2_thiolate_retains_R_label :
    cipConfig ligandPriority (backsideAttack chiralCHBrClF "SH" 0) = .R := by decide

/-- Double $S_N2$ (e.g., via intermediate azide displacement and second iodide attack)
restores exact 3D spectator positions and `(R)` configuration. -/
theorem double_sn2_ngp_retains_R :
    cipConfig ligandPriority (backsideAttack (backsideAttack chiralCHBrClF "N3" 0) "I" 0) = .R := by
  decide

end Stereochem
end Orgchem
