import Orgchem

/-!
# 第 2 章第 2 节：箭推法（Arrow-Pushing）与共振等价关系

本节演示如何将弯曲箭头电子转移形式化为多步 `Mechanism`，并验证共振极限式在
`ResonanceEquiv` 下保持元素、净电荷、总电子数和 σ 骨架不变。
-/

namespace Tutorial.C02.S02

open Orgchem
open Orgchem.Molecule
open Orgchem.ArrowPush
open Orgchem.Resonance

-- 甲醛（C=O）：索引 0 为碳 C，索引 1 为氧 O
def formaldehyde : Molecule := mol!"C=O"

-- 第 1 步：将 C=O 的 π 键断键为氧上的孤对电子，得到两性离子 C⁺-O⁻
def zwitterion : Molecule :=
  match bondToLonePair formaldehyde 0 1 with
  | some m => m
  | none => formaldehyde

-- 第 2 步：氧把一对孤对电子推回碳，恢复 C=O 双键
def reformed : Molecule :=
  match lonePairToBond zwitterion 1 0 with
  | some m => m
  | none => zwitterion

theorem step1_ok : ArrowStep formaldehyde zwitterion := by
  apply ArrowStep.bondToLonePair 0 1
  decide

theorem step2_ok : ArrowStep zwitterion reformed := by
  apply ArrowStep.lonePairToBond 1 0
  decide

-- 组合成两步机理，直接调用通用守恒定理
theorem roundTrip_mech : Mechanism formaldehyde reformed :=
  Mechanism.step step1_ok (Mechanism.step step2_ok (Mechanism.refl _))

theorem roundTrip_charge_zero : reformed.netCharge = 0 := by
  rw [roundTrip_mech.preserves_netCharge]
  decide

theorem roundTrip_valid : reformed.ValidMolecule :=
  roundTrip_mech.preserves_valid (by chem_valid)

-- 共振等价演示：甲酸根 [O-]C=O <-> O=C[O-] 保持净电荷 -1 与 σ 骨架一致
example : ResonanceEquiv formate1 formate2 := formate_resonance_equiv
example : SameSigmaSkeleton formate1 formate2 := formate_resonance_equiv.preserves_sigmaSkeleton

end Tutorial.C02.S02
