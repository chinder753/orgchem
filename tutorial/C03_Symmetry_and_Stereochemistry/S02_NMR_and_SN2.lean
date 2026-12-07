import Orgchem

/-!
# 第 3 章第 2 节：图自同构 NMR 等价性与 $S_4$ 置换推导的 $S_N2$ 翻转

本节涵盖：
1. 基于离域芳香共振键级的 ¹³C NMR 化学等价信号计数与异构体唯一识别；
2. 由四面体 $S_4$ 配体置换奇偶性与 CIP 优先级共同推导的 $S_N2$ 瓦尔登翻转、
   亲核试剂优先级反常案例（`SH⁻` 物理翻转但保持 `(R)` 标号）与 NGP 双翻转几何恢复。
-/

namespace Tutorial.C03.S02

open Orgchem
open Orgchem.Symmetry
open Orgchem.Stereochem

-- 离域共振平均下的 ¹³C NMR 信号组数：吡啶=3、苯酚=4、吡咯=2
theorem pyridine_deloc_nmr : delocalizedCarbon13NMRSignals (mol!"c1ccncc1") = 3 := by decide
theorem phenol_deloc_nmr   : delocalizedCarbon13NMRSignals (mol!"c1ccc(O)cc1") = 4 := by decide
theorem pyrrole_deloc_nmr  : delocalizedCarbon13NMRSignals (mol!"[nH]1cccc1") = 2 := by decide

-- 在 C5H10O 酮类异构体中，“¹³C NMR 恰有 3 组信号”唯一锁定 3-戊酮
theorem c5_ketone_unique :
    filterByCarbon13NMR
      [ ("3-pentanone", mol!"CCC(=O)CC")
      , ("3-methyl-2-butanone", mol!"CC(=O)C(C)C")
      , ("2-pentanone", mol!"CCCC(=O)C") ] 3 = ["3-pentanone"] := by decide

-- 物理背面进攻对非离去旁观基团施以一次对换：连做两次严格恢复全部旁观基团的 3D 位置
theorem ngp_geometry_restored {α : Type} (ligands : Fin 4 → α) (nu₁ nu₂ : α) (pos : Fin 4) :
    backsideAttack (backsideAttack ligands nu₁ pos) nu₂ pos =
      (fun i => if i == pos then nu₂ else ligands i) :=
  double_backsideAttack_same_site ligands nu₁ nu₂ pos

-- 用 I⁻ 取代 Br⁻ 保持 CIP 相对排序，触发 (R) -> (S) 翻转；
-- 用 SH⁻ 取代 Br⁻ 虽物理翻转，但因 S(16) < Cl(17) 改变 CIP 排序而保持 (R) 标号
theorem sn2_iodide_inverts :
    cipConfig ligandPriority (backsideAttack chiralCHBrClF "I" 0) = .S :=
  single_sn2_iodide_inverts_to_S

theorem sn2_thiolate_cip_subtlety :
    cipConfig ligandPriority (backsideAttack chiralCHBrClF "SH" 0) = .R :=
  single_sn2_thiolate_retains_R_label

end Tutorial.C03.S02
