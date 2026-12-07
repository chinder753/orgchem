namespace Orgchem
namespace Pericyclic

/-- Reaction activation mode: thermal (`Δ`) vs. photochemical (`hν`). -/
inductive Activation where
  | thermal
  | photochemical
  deriving DecidableEq, Repr

/-- Stereochemical ring-closing rotation mode for electrocyclic reactions. -/
inductive Rotation where
  | conrotatory
  | disrotatory
  deriving DecidableEq, Repr

/-- Relative phase of the two terminal p-orbital lobes in a linear conjugated polyene. -/
inductive PhaseRel where
  | same
  | opposite
  deriving DecidableEq, Repr

/-- Transition-state orbital array topology: Hückel (0 phase inversions) vs. Möbius (1 phase inversion). -/
inductive TSTopology where
  | huckel
  | mobius
  deriving DecidableEq, Repr

/-! ### 1. Woodward-Hoffmann Frontier Molecular Orbital (FMO) Model -/

/-- For a conjugated polyene with `2n` π-electrons (`n ≥ 1`):
- under thermal activation, the frontier orbital is HOMO = `ψ_n` (index `n`)
- under photochemical activation, an electron is promoted to LUMO = `ψ_{n+1}` (index `n + 1`). -/
def frontierOrbitalIndex (n : Nat) (act : Activation) : Nat :=
  match act with
  | .thermal => n
  | .photochemical => n + 1

/-- In a linear polyene MO `ψ_k` (1-indexed), the number of interior nodes is `k - 1`.
Hence `ψ_1, ψ_3, ψ_5, ...` (odd `k`, even nodes) have `.same` terminal phase,
while `ψ_2, ψ_4, ψ_6, ...` (even `k`, odd nodes) have `.opposite` terminal phase. -/
def terminalPhase (k : Nat) : PhaseRel :=
  if k % 2 == 1 then .same else .opposite

/-- To achieve bonding (in-phase) overlap upon ring closure:
- `.same` terminal phase requires `.disrotatory` motion;
- `.opposite` terminal phase requires `.conrotatory` motion. -/
def requiredRotation : PhaseRel → Rotation
  | .same => .disrotatory
  | .opposite => .conrotatory

/-- **Woodward-Hoffmann Selection Rule** for `2n` π-electron electrocyclization. -/
def woodwardHoffmannAllowed (n : Nat) (act : Activation) (rot : Rotation) : Prop :=
  rot = requiredRotation (terminalPhase (frontierOrbitalIndex n act))

instance instDecidableWoodwardHoffmannAllowed (n : Nat) (act : Activation) (rot : Rotation) :
    Decidable (woodwardHoffmannAllowed n act rot) := by
  unfold woodwardHoffmannAllowed
  infer_instance

/-! ### 2. Dewar-Zimmerman Transition-State Aromaticity Model -/

/-- Transition-state orbital topology induced by ring-closing rotation:
- `.disrotatory` closure creates a Hückel array (0 phase inversions);
- `.conrotatory` closure creates a Möbius array (1 phase inversion). -/
def tsTopologyOf : Rotation → TSTopology
  | .disrotatory => .huckel
  | .conrotatory => .mobius

/-- Ground-state aromaticity for a `2n` π-electron cyclic transition state:
- Hückel topology is aromatic iff `2n = 4k + 2`, i.e. `n` is odd (`n % 2 = 1`);
- Möbius topology is aromatic iff `2n = 4k`, i.e. `n` is even (`n % 2 = 0`). -/
def isGroundStateAromatic (n : Nat) : TSTopology → Prop
  | .huckel => n % 2 = 1
  | .mobius => n % 2 = 0

instance instDecidableIsGroundStateAromatic (n : Nat) (top : TSTopology) :
    Decidable (isGroundStateAromatic n top) := by
  cases top <;> unfold isGroundStateAromatic <;> infer_instance

/-- **Dewar-Zimmerman Selection Rule** for `2n` π-electron electrocyclization:
- thermal reactions proceed through a ground-state aromatic transition state;
- photochemical reactions proceed through an excited-state (Baird) aromatic transition state,
  reversing the ground-state aromaticity condition. -/
def dewarZimmermanAllowed (n : Nat) (act : Activation) (rot : Rotation) : Prop :=
  match act with
  | .thermal => isGroundStateAromatic n (tsTopologyOf rot)
  | .photochemical => ¬ isGroundStateAromatic n (tsTopologyOf rot)

instance instDecidableDewarZimmermanAllowed (n : Nat) (act : Activation) (rot : Rotation) :
    Decidable (dewarZimmermanAllowed n act rot) := by
  cases act <;> unfold dewarZimmermanAllowed <;> infer_instance

/-! ### 3. Meta-Chemistry Equivalence & Structural Theorems -/

/-- **Main Meta-Chemistry Equivalence Theorem**:
For any number of π-electron pairs `n`, any activation mode (`thermal`/`photochemical`),
and any rotation (`conrotatory`/`disrotatory`), the Woodward-Hoffmann FMO selection rule
is logically equivalent to the Dewar-Zimmerman transition-state aromaticity rule. -/
theorem woodwardHoffmann_iff_dewarZimmerman (n : Nat) (act : Activation) (rot : Rotation) :
    woodwardHoffmannAllowed n act rot ↔ dewarZimmermanAllowed n act rot := by
  unfold woodwardHoffmannAllowed dewarZimmermanAllowed
  unfold frontierOrbitalIndex terminalPhase requiredRotation tsTopologyOf isGroundStateAromatic
  cases act <;> cases rot <;> cases h : n % 2 with
  | zero => simp [h, Nat.add_mod]
  | succ k =>
    have hk : k = 0 := by have := Nat.mod_lt n (by decide : 0 < 2); omega
    subst hk
    simp [h, Nat.add_mod]

/-- **Uniqueness of Allowed Stereochemical Mode**:
For any `n` and activation mode, at most one rotation mode is Woodward-Hoffmann allowed. -/
theorem electrocyclic_unique_rotation (n : Nat) (act : Activation) (r1 r2 : Rotation)
    (h1 : woodwardHoffmannAllowed n act r1)
    (h2 : woodwardHoffmannAllowed n act r2) :
    r1 = r2 := by
  unfold woodwardHoffmannAllowed at h1 h2
  exact h1.trans h2.symm

/-- **Thermal / Photochemical Stereochemical Reversal**:
Switching between thermal and photochemical activation strictly flips which rotation is allowed. -/
theorem thermal_photochemical_opposite (n : Nat) (rot : Rotation) :
    woodwardHoffmannAllowed n .thermal rot ↔ ¬ woodwardHoffmannAllowed n .photochemical rot := by
  unfold woodwardHoffmannAllowed frontierOrbitalIndex terminalPhase requiredRotation
  cases rot <;> cases h : n % 2 with
  | zero => simp [h, Nat.add_mod]
  | succ k =>
    have hk : k = 0 := by have := Nat.mod_lt n (by decide : 0 < 2); omega
    subst hk
    simp [h, Nat.add_mod]

/-! ### 4. Verified Concrete Electrocyclic Examples -/

-- 4π system (1,3-butadiene, n = 2): thermal -> conrotatory, photochemical -> disrotatory
theorem butadiene_4pi_thermal_conrotatory :
    woodwardHoffmannAllowed 2 .thermal .conrotatory ∧
    dewarZimmermanAllowed 2 .thermal .conrotatory := by decide

theorem butadiene_4pi_thermal_disrotatory_forbidden :
    ¬ woodwardHoffmannAllowed 2 .thermal .disrotatory := by decide

theorem butadiene_4pi_photochemical_disrotatory :
    woodwardHoffmannAllowed 2 .photochemical .disrotatory ∧
    dewarZimmermanAllowed 2 .photochemical .disrotatory := by decide

-- 6π system (1,3,5-hexatriene, n = 3): thermal -> disrotatory, photochemical -> conrotatory
theorem hexatriene_6pi_thermal_disrotatory :
    woodwardHoffmannAllowed 3 .thermal .disrotatory ∧
    dewarZimmermanAllowed 3 .thermal .disrotatory := by decide

theorem hexatriene_6pi_photochemical_conrotatory :
    woodwardHoffmannAllowed 3 .photochemical .conrotatory ∧
    dewarZimmermanAllowed 3 .photochemical .conrotatory := by decide

-- 8π system (octatetraene, n = 4): thermal -> conrotatory, photochemical -> disrotatory
theorem octatetraene_8pi_thermal_conrotatory :
    woodwardHoffmannAllowed 4 .thermal .conrotatory ∧
    dewarZimmermanAllowed 4 .thermal .conrotatory := by decide

theorem octatetraene_8pi_photochemical_disrotatory :
    woodwardHoffmannAllowed 4 .photochemical .disrotatory ∧
    dewarZimmermanAllowed 4 .photochemical .disrotatory := by decide

/-! ### 5. Suprafacial [m + n] Cycloaddition Rules -/

/-- Suprafacial `[m + n]` cycloaddition selection rule (total π-electrons `m + n`):
- thermal `[m + n]_s` allowed iff `(m + n) % 4 = 2` (Hückel `4k+2`);
- photochemical `[m + n]_s` allowed iff `(m + n) % 4 = 0` (Baird `4k`). -/
def cycloadditionAllowed (m n : Nat) (act : Activation) : Prop :=
  match act with
  | .thermal => (m + n) % 4 = 2
  | .photochemical => (m + n) % 4 = 0

instance instDecidableCycloadditionAllowed (m n : Nat) (act : Activation) :
    Decidable (cycloadditionAllowed m n act) := by
  cases act <;> unfold cycloadditionAllowed <;> infer_instance

/-- Diels-Alder `[4 + 2]` cycloaddition is thermally allowed. -/
theorem diels_alder_4plus2_thermal_allowed :
    cycloadditionAllowed 4 2 .thermal := by decide

/-- Suprafacial `[2 + 2]` cycloaddition is thermally forbidden, but photochemically allowed. -/
theorem cycloaddition_2plus2_thermal_forbidden :
    ¬ cycloadditionAllowed 2 2 .thermal := by decide

theorem cycloaddition_2plus2_photochemical_allowed :
    cycloadditionAllowed 2 2 .photochemical := by decide

end Pericyclic
end Orgchem
