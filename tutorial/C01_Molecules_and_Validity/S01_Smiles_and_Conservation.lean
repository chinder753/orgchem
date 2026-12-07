import Orgchem

/-!
# 第 1 章第 1 节：SMILES 编译期分子构建与守恒不变量

本节介绍如何用 `mol!"..."` 在编译期构造合法分子，并验证：
1. 价键与形式电荷合法性（`ValidMolecule` / `by chem_valid`）
2. 不饱和度公式与图论关系（`ihd` / `ihd2_eq_twice_rings_plus_pi`）
3. 标称分子量与质谱氮律（`nominalMass` / `nitrogen_rule`）
-/

namespace Tutorial.C01.S01

open Orgchem
open Orgchem.Molecule
open Orgchem.IHD
open Orgchem.MassSpec

-- 编译期解析 SMILES 字符串，自动补全隐式氢并分配孤对电子
def ethanol  : Molecule := mol!"CCO"
-- 小写芳香原子会自动执行 Kekulé 完美匹配
def benzene  : Molecule := mol!"c1ccccc1"
def glycine  : Molecule := mol!"NCC(=O)O"

-- 使用 `chem_valid` 策略自动检查端点、无重边、形式电荷与八隅体上限
theorem ethanol_valid : ethanol.ValidMolecule := by chem_valid
theorem benzene_valid : benzene.ValidMolecule := by chem_valid

-- 验证分子式与不饱和度（苯环：1 个环 + 3 个 π 键，IHD = 4）
theorem ethanol_formula : ethanol.formula = "C2H6O" := by decide
theorem benzene_ihd     : benzene.ihd = 4 := by decide

-- 实例化质谱“氮律”定理：中性合法分子的标称质量奇偶性与氮原子数奇偶性一致
theorem glycine_mass : glycine.nominalMass = 75 := by decide

theorem glycine_nitrogen_rule :
    glycine.nominalMass % 2 = glycine.countElement .N % 2 :=
  nitrogen_rule glycine (by chem_valid) (by decide)

end Tutorial.C01.S01
