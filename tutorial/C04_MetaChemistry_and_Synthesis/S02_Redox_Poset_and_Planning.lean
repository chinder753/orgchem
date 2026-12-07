import Orgchem

/-!
# 第 4 章第 2 节：氧化还原不可达性、偏序集与可验证合成规划

本节汇总：
1. 氧化态不变量与不可达性证明（`redoxNeutral_unreachable`）；
2. 碳正离子偏序集对竞争效应的诚实不可比判定；
3. 自动搜索保护基正交路线并输出形式化可靠性证明（`planSynthesisRoute_sound`）。
-/

namespace Tutorial.C04.S02

open Orgchem
open Orgchem.Redox
open Orgchem.QualitativeOrder
open Orgchem.QualitativeOrder.Carbocation
open Orgchem.ProtectingGroups
open Orgchem.Retrosynthesis

-- 乙醇（-4）与乙醛（-2）的碳氧化态不同，任何氧化还原中性试剂库都无法连通两者
theorem ethanol_to_acetaldehyde_impossible
    (Lib : List ReactionRule) (hNeutral : ∀ R ∈ Lib, RedoxNeutral R) :
    ¬ Reachable Lib (mol!"CCO") (mol!"CC=O") := by
  apply redoxNeutral_unreachable Lib hNeutral
  decide

-- 当超共轭取代度与 π 共振发生竞争时，偏序集诚实标记为不可比，并且可构造两个相反排序的单调能量见证
theorem competing_effects_incomparable :
    Incomparable tertiaryCation primaryAllylicCation := by decide

theorem competing_effects_can_reverse :
    ∃ E₁ E₂ : Carbocation → Int,
      IsMonotoneEnergy E₁ ∧ IsMonotoneEnergy E₂ ∧
      E₁ primaryAllylicCation < E₁ tertiaryCation ∧
      E₂ tertiaryCation < E₂ primaryAllylicCation :=
  incomparable_witness_reversal competing_effects_incomparable

-- 自动搜出 4 步正交路线并保证通过 `auditRoute` 审计
def startState : SynthesisState := [("C1", .hydroxyl), ("C3", .ketone), ("C5", .ester)]
def goalState  : SynthesisState := [("C1", .hydroxyl), ("C3", .bnEther), ("C5", .ester)]

theorem planned_route_4_steps :
    (planSynthesisRoute startState goalState 5).map List.length = some 4 := by decide

theorem planned_route_verified (steps : List SynthesisStep)
    (h : planSynthesisRoute startState goalState 5 = some steps) :
    auditRoute startState steps = .ok goalState :=
  planSynthesisRoute_sound h

-- 正交脱保护步骤（TBAF 与 H2/Pd-C）在执行顺序上严格可交换
def deprotState : SynthesisState := [("C1", .tbsEther), ("C3", .bnEther), ("C5", .ester)]

theorem deprotections_commute :
    auditRoute deprotState
      [ { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl }
      , { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl } ] =
    auditRoute deprotState
      [ { reagent := .h2PdC, targetSite := "C3", resultGroup := .hydroxyl }
      , { reagent := .tbaf, targetSite := "C1", resultGroup := .hydroxyl } ] := by
  decide

end Tutorial.C04.S02
