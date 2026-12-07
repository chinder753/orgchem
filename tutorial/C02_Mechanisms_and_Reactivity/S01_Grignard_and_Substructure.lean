import Orgchem

/-!
# 第 2 章第 1 节：官能团子图匹配与“格式试剂防误伤”类型检查

本节展示如何把经验规则建模为带类型前提的函数，防止合成路线出现低级误伤硬伤。
-/

namespace Tutorial.C02.S01

open Orgchem
open Orgchem.Molecule
open Orgchem.Reactions.Grignard

-- 4-羟基-2-丁酮：同时含酮羰基（C=O）和游离羟基（-OH）
def unprotectedKetone : Molecule := mol!"CC(=O)CCO"
-- 硅醚保护后的酮（-OH 已转为 -O-SiH3）
def protectedKetone   : Molecule := mol!"CC(=O)CCO[SiH3]"

-- 未保护底物含有活泼氢，无法提供 `¬ m.HasAcidicProton` 证明
theorem unprotected_has_acidic : unprotectedKetone.HasAcidicProton := by decide

-- 硅醚保护后不再含活泼氢，满足格式试剂安全前提
theorem protected_no_acidic : ¬ protectedKetone.HasAcidicProton := by decide

theorem protected_grignard_ok :
    checkGrignardCompatibility protectedKetone = .compatible := by decide

-- 结合手写验证好的三步保护—格式试剂加成—脱保护路线，验证目标产物分子式 `C5H12O2`
example : targetDiol.ValidMolecule := targetDiol_valid
example : targetDiol.formula = "C5H12O2" := targetDiol_formula

end Tutorial.C02.S01
