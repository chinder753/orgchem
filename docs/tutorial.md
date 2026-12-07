# 分章动手教程（Tutorial — *Mathematics in Lean* 风格）

本教程仿照 *Mathematics in Lean* 按章节与小节组织，全部源码位于独立的 [`tutorial/`](../tutorial/Tutorial.lean) 目录中，并配备详细中文注释。你可以直接编译全部教程章节：

```bash
lake build Tutorial
```

## 章节目录

| 章节 | 小节文件 | 核心内容 |
| :--- | :--- | :--- |
| **第 1 章：分子与守恒律** | [`C01_Molecules_and_Validity/S01_Smiles_and_Conservation.lean`](../tutorial/C01_Molecules_and_Validity/S01_Smiles_and_Conservation.lean) | `mol!"..."` 编译期解析、`by chem_valid`、`ihd`、标称质量与质谱氮律 `nitrogen_rule` |
| **第 2 章：机理与反应性** | [`C02_Mechanisms_and_Reactivity/S01_Grignard_and_Substructure.lean`](../tutorial/C02_Mechanisms_and_Reactivity/S01_Grignard_and_Substructure.lean) | `HasAcidicProton`、`checkGrignardCompatibility`、格式试剂安全前提与三步验证 |
| **第 2 章：机理与反应性** | [`C02_Mechanisms_and_Reactivity/S02_ArrowPush_and_Resonance.lean`](../tutorial/C02_Mechanisms_and_Reactivity/S02_ArrowPush_and_Resonance.lean) | `bondToLonePair` / `lonePairToBond` 可逆 `Mechanism` 守恒与甲酸根共振等价 `ResonanceEquiv` |
| **第 3 章：对称与立体化学** | [`C03_Symmetry_and_Stereochemistry/S01_CIP_and_SmilesStereo.lean`](../tutorial/C03_Symmetry_and_Stereochemistry/S01_CIP_and_SmilesStereo.lean) | `findChiralCenters`、`cipCompare`（重键虚原子规则）与三取代烯烃 `E`/`Z` 推断 |
| **第 3 章：对称与立体化学** | [`C03_Symmetry_and_Stereochemistry/S02_NMR_and_SN2.lean`](../tutorial/C03_Symmetry_and_Stereochemistry/S02_NMR_and_SN2.lean) | 离域 $^{13}\text{C}$ NMR 计数、$\text{C}_5\text{H}_{10}\text{O}$ 异构体唯一识别、$S_4$ 置换推导的 $S_N2$ 翻转与 `SH⁻` 反常保留 |
| **第 4 章：元化学与合成规划** | [`C04_MetaChemistry_and_Synthesis/S01_Pericyclic_and_Aromaticity.lean`](../tutorial/C04_MetaChemistry_and_Synthesis/S01_Pericyclic_and_Aromaticity.lean) | Woodward-Hoffmann ↔ Dewar-Zimmerman 等价、图上 Hückel/Baird 芳香性与对偶定理 |
| **第 4 章：元化学与合成规划** | [`C04_MetaChemistry_and_Synthesis/S02_Redox_Poset_and_Planning.lean`](../tutorial/C04_MetaChemistry_and_Synthesis/S02_Redox_Poset_and_Planning.lean) | 氧化还原不可达性、偏序冲突 `Incomparable`、`planSynthesisRoute_sound` 与正交步骤可交换性 |

---

## 快速演练概览

### 第 1 章：从 SMILES 到氮律

```lean
def ethanol  : Molecule := mol!"CCO"
def benzene  : Molecule := mol!"c1ccccc1"
def glycine  : Molecule := mol!"NCC(=O)O"

theorem ethanol_valid : ethanol.ValidMolecule := by chem_valid
theorem benzene_ihd   : benzene.ihd = 4 := by decide
theorem glycine_nitrogen_rule :
    glycine.nominalMass % 2 = glycine.countElement .N % 2 :=
  nitrogen_rule glycine (by chem_valid) (by decide)
```

### 第 2 章：防误伤类型检查与箭推守恒

```lean
-- 游离羟基触发保护要求，硅醚保护后通过兼容性检查
theorem unprotected_has_acidic : (mol!"CC(=O)CCO").HasAcidicProton := by decide
theorem protected_grignard_ok :
    checkGrignardCompatibility (mol!"CC(=O)CCO[SiH3]") = .compatible := by decide

-- 组合多步箭推操作为 `Mechanism` 后，净电荷与合法性自动守恒
theorem roundTrip_charge_zero : reformed.netCharge = 0 := by
  rw [roundTrip_mech.preserves_netCharge]
  decide
```

### 第 3 章：CIP 立体规则与离域对称性

```lean
-- 三取代烯烃按 CIP 优先级自动推断 E/Z
theorem trisub_ez_E : ((parseSmilesStereo "Cl/C(F)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .E)] := by decide
theorem trisub_ez_Z : ((parseSmilesStereo "F/C(Cl)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .Z)] := by decide

-- 共振平均键级下的 13C NMR 信号数
theorem pyridine_deloc_nmr : delocalizedCarbon13NMRSignals (mol!"c1ccncc1") = 3 := by decide
```

### 第 4 章：元理论、图芳香性与认证规划

```lean
-- 图上 Hückel / Baird 芳香性自动判别
theorem tropylium_aromatic : classifyAromaticity (mol!"C1=CC=C[CH+]C=C1") = .aromatic := by decide
theorem cbd_antiaromatic   : classifyAromaticity (mol!"C1=CC=C1") = .antiaromatic := by decide
theorem cbd_baird_aromatic : classifyBairdAromaticity (mol!"C1=CC=C1") = .aromatic := by decide

-- 自动搜出 4 步正交路线并由 `planSynthesisRoute_sound` 认证
theorem planned_route_verified (steps : List SynthesisStep)
    (h : planSynthesisRoute startState goalState 5 = some steps) :
    auditRoute startState steps = .ok goalState :=
  planSynthesisRoute_sound h
```

---

## 课后小练习

1. **CLI 实验**：用命令行检验吡咯 `[nH]1cccc1` 与䓬阳离子 `C1=CC=C[CH+]C=C1`，观察它们的 `aromaticity`、`nominal_mass` 与 `nmr_13c_delocalized`：
   ```bash
   lake exe orgchem check-smiles-json "[nH]1cccc1"
   lake exe orgchem check-smiles-json "C1=CC=C[CH+]C=C1"
   ```
2. **新增教程小节**：在 [`tutorial/C04_MetaChemistry_and_Synthesis/`](../tutorial/C04_MetaChemistry_and_Synthesis/S01_Pericyclic_and_Aromaticity.lean) 新增一节练习，验证环辛四烯 `C1=CC=CC=CC=C1`（8$\pi$）若共平面则按 8 个 $\pi$ 电子计为反芳香性，并测试不同取代基对 Baldwin 成环规则的影响。
3. **保护基路线规划**：将第 4 章第 2 节的目标改为 `[("C1", .aldehyde), ("C3", .bnEther), ("C5", .ester)]`，验证 `planSynthesisRoute` 自动加出 `PCC` 氧化步。
