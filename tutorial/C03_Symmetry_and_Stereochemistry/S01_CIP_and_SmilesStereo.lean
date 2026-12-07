import Orgchem

/-!
# 第 3 章第 1 节：CIP 优先规则与 SMILES 立体解析（`@`/`@@`、`/`/`\`）

本节展示 Cahn-Ingold-Prelog 序列规则（含重键虚原子展开），以及如何将其用于
四面体手性中心检测和三取代烯烃 `E`/`Z` 构型判定。
-/

namespace Tutorial.C03.S01

open Orgchem
open Orgchem.CIP
open Orgchem.Smiles
open Orgchem.Stereochem

-- 甘油醛 `O=CC(O)CO`：索引 2 为手性中心 C2，索引 1 为 -CHO，索引 4 为 -CH2OH
theorem glyceraldehyde_chiral : findChiralCenters (mol!"O=CC(O)CO") = [2] := by decide

-- 依据 CIP 重键虚原子规则：C=O 等价于连接两个 O，故 -CHO（1）优先于 -CH2OH（4）
theorem glyceraldehyde_cip : cipCompare (mol!"O=CC(O)CO") 2 1 4 = .gt := by decide

-- SMILES 四面体 `@` / `@@` 标记提取
theorem smiles_chiral_ccw :
    ((parseSmilesStereo "[C@H](Br)(Cl)F").map (·.chiralTags)) = .ok [(0, .ccw)] := by decide

-- 三取代烯烃 CIP 驱动 `E`/`Z` 判定：
-- `Cl/C(F)=C/Br` 中高优先级 Cl（下）与 Br（上）位于异侧 -> `E`
theorem trisub_ez_E :
    ((parseSmilesStereo "Cl/C(F)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .E)] := by decide

-- `F/C(Cl)=C/Br` 中 F 向下故高优先级 Cl 推断向上，与 Br 同侧 -> `Z`
theorem trisub_ez_Z :
    ((parseSmilesStereo "F/C(Cl)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .Z)] := by decide

end Tutorial.C03.S01
