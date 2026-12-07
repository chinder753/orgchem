# Orgchem — 纯 Lean 4 形式化有机化学推理内核

`orgchem` 是一个基于 **Lean 4（`v4.36.0`）** 构建的**零外部依赖、零 `sorry`** 定性有机化学形式化内核与验证器。它不替代量子化学计算来预测连续活化能垒，而是将有机化学中的离散分子图、价键/电子守恒律、立体翻转、官能团兼容性、周环对称性定则与氧化态不变量编码为可编译检查（`decide` / `chem_valid`）与机器可验证的数学定理。

## 核心特性

- **零依赖 & 极速编译**：纯 Lean 4 标准库实现，不依赖 Mathlib，全仓构建仅需数秒。
- **分子图与严格守恒律**（[`Orgchem/Molecule.lean`](Orgchem/Molecule.lean)）：可判定的 `ValidMolecule`（合法端点、无重边、形式电荷公式 $FC = V - (2\cdot LP + B)$、价层上限），并形式化证明分子图握手引理与总价电子守恒定理。
- **编译期 SMILES 宏 `mol!"..."` 与自动 Kekulé 化**（[`Orgchem/Smiles.lean`](Orgchem/Smiles.lean)）：在类型检查阶段直接解析 SMILES（含支链、环闭合、形式电荷方括号 `[CH3-]`/`[SiH3]`/`[nH]`、以及芳香原子 `c`/`n`/`o`/`s` 自动 Kekulé 化），非法结构或超价碳直接触发编译报错。
- **基元箭推法与多步机理守恒**（[`Orgchem/ArrowPush.lean`](Orgchem/ArrowPush.lean)）：形式化弯曲箭头基元操作（孤对电子成键、断键为孤对电子、协同双箭头推动），证明单步 `ArrowStep` 及任意多步 `Mechanism` 对元素、净电荷、总价电子数和分子合法性的严格保持。
- **防幻觉合成审计与保护基正交性**（[`Orgchem/Reactions/Grignard.lean`](Orgchem/Reactions/Grignard.lean), [`Orgchem/ProtectingGroups.lean`](Orgchem/ProtectingGroups.lean)）：
  - 将“格式试剂禁止含活泼氢”建模为依赖类型约束 `¬ m.HasAcidicProton`；
  - 建立试剂 × 官能团正交兼容性矩阵，提供多步合成路线审计器 `auditRoute`，精确返回冲突步号、位点与化学原因。
- **“元化学”与不可达性证明**（[`Orgchem/Pericyclic.lean`](Orgchem/Pericyclic.lean), [`Orgchem/Redox.lean`](Orgchem/Redox.lean), [`Orgchem/IHD.lean`](Orgchem/IHD.lean)）：
  - 证明电环化反应中 **Woodward-Hoffmann 前线轨道定则** 与 **Dewar-Zimmerman 过渡态芳香性定则** 严格等价；
  - 证明 `totalOxidationState_eq_netCharge` 以及氧化还原中性反应库的不可达性定理 `redoxNeutral_unreachable`；
  - 证明不饱和度公式与图论关系 $2\cdot\text{IHD} = 2(|E| - |V| + 1 + \pi)$。
- **图同构、$^{13}\text{C}$ NMR 等价性、立体化学与偏序推理**（[`Orgchem/Symmetry.lean`](Orgchem/Symmetry.lean), [`Orgchem/Stereochem.lean`](Orgchem/Stereochem.lean), [`Orgchem/QualitativeOrder.lean`](Orgchem/QualitativeOrder.lean), [`Orgchem/Baldwin.lean`](Orgchem/Baldwin.lean)）：
  - 分子图同构 `MolEquiv` 及重原子自同构轨道计数（支持异构体 $^{13}\text{C}$ NMR 唯一性筛选）；
  - $S_N2$ 瓦尔登翻转、邻基参与（NGP）双翻转构型保持与任意步奇偶性定理；
  - 碳正离子稳定性的无参数偏序推理（竞争效应诚实标记为 `incomparable`，杜绝逻辑爆炸）；
  - Baldwin 3–7 元环成环倾向规则。

## 快速开始

### 环境要求

- Lean 4 工具链：`leanprover/lean4:v4.36.0`（见 [`lean-toolchain`](lean-toolchain)）

### 常用命令

```bash
# 构建核心库与可执行程序
lake build

# 运行全量编译期 + 运行时测试套件（37/37 检查项）
lake test

# 运行完整内核演示
lake exe orgchem

# 使用 CLI 子命令校验任意 SMILES 分子（支持纯文本或 JSON 格式）
lake exe orgchem check-smiles "CC(=O)CCO"
lake exe orgchem check-smiles "c1ccccc1"
lake exe orgchem check-smiles-json "C1=CC=C[CH+]C=C1"

# 编译分章动手教程（Mathematics in Lean 风格）
lake build Tutorial

# 构建全部 16 个独立示例模块
lake build GrignardDemo PericyclicDemo RedoxDemo PosetDemo SymmetryDemo StereochemDemo ProtectingGroupsDemo AromaticIHDDemo BaldwinDemo CIPDemo RetrosynthesisDemo ArrowPushDemo SmilesStereoDemo MassSpecDemo ResonanceDemo AromaticityDemo
```

`lake exe orgchem check-smiles "c1ccccc1"` 输出示例：

```text
[VERIFIED SMILES] c1ccccc1
  Formula          : C6H6
  Atoms / Bonds    : 12 atoms, 12 bonds
  ValidMolecule    : true
  Net Charge       : 0
  IHD              : 4
  Carbon Ox State  : -6
  13C NMR Signals  : 1 (delocalized)
  Chiral Centers   : []
  SMILES Stereo    : chiralTags=[], ezBonds=[]
  Grignard Check   : COMPATIBLE
```

`lake exe orgchem check-smiles-json "C1=CC=C[CH+]C=C1"` 输出示例：

```json
{"valid":true,"smiles":"C1=CC=C[CH+]C=C1","formula":"C7H7","nominal_mass":91,"atoms":14,"bonds":14,"net_charge":1,"ihd":4,"carbon_os":-6,"nmr_13c_delocalized":4,"aromaticity":"aromatic","chiral_centers":[],"smiles_chiral_tags":[],"ez_bonds":[],"grignard_compatible":true,"grignard_message":""}
```

## 代码片段示例

```lean
import Orgchem

open Orgchem
open Orgchem.Molecule
open Orgchem.Pericyclic
open Orgchem.Redox
open Orgchem.Symmetry
open Orgchem.IHD

-- 1. 编译期 SMILES 解析与价键/芳香性验证
def benzene : Molecule := mol!"c1ccccc1"
example : benzene.ValidMolecule := by chem_valid
example : benzene.ihd = 4 := by decide
example : carbon13NMRSignals benzene = 1 := by decide

-- 2. Woodward-Hoffmann 与 Dewar-Zimmerman 选择定则等价定理
example (n : Nat) (act : Activation) (rot : Rotation) :
    woodwardHoffmannAllowed n act rot ↔ dewarZimmermanAllowed n act rot :=
  woodwardHoffmann_iff_dewarZimmerman n act rot

-- 3. 氧化还原中性反应库无法将乙醇转化为乙醛
example (Lib : List ReactionRule) (hNeutral : ∀ R ∈ Lib, RedoxNeutral R) :
    ¬ Reachable Lib (mol!"CCO") (mol!"CC=O") := by
  apply redoxNeutral_unreachable Lib hNeutral
  decide
```

## 模块清单

| 模块 | 职责与核心内容 |
| :--- | :--- |
| [`Orgchem/Molecule.lean`](Orgchem/Molecule.lean) | 元素、原子、键级、分子图、可判定 `ValidMolecule`、握手引理与电子守恒 |
| [`Orgchem/Substructure.lean`](Orgchem/Substructure.lean) | 羟基、活泼氢、酮羰基、硅醚子图匹配及 `findAcidicProtons` 完备性 |
| [`Orgchem/ArrowPush.lean`](Orgchem/ArrowPush.lean) | 孤对电子/成键/协同双箭头推动、`ArrowStep`、`Mechanism` 与多步守恒证明 |
| [`Orgchem/Reactions/Grignard.lean`](Orgchem/Reactions/Grignard.lean) | 格式试剂防误伤羟基类型约束与保护—加成—脱保护三步验证 |
| [`Orgchem/Smiles.lean`](Orgchem/Smiles.lean) | SMILES 解析器、芳香 Kekulé 化、CIP→`R`/`S`/`E`/`Z` 推断与编译期 `mol!"..."` elaborator |
| [`Orgchem/SmilesExamples.lean`](Orgchem/SmilesExamples.lean) | 乙醇、4-羟基-2-丁酮、环己酮、甲基负离子等编译期 SMILES 验证示例 |
| [`Orgchem/Pericyclic.lean`](Orgchem/Pericyclic.lean) | 电环化 WH ↔ DZ 等价证明、热/光反转及同面 `[4+2]`/`[2+2]` 环加成 |
| [`Orgchem/Redox.lean`](Orgchem/Redox.lean) | Pauling 电负性氧化态、`totalOxidationState_eq_netCharge` 与不可达性证明 |
| [`Orgchem/QualitativeOrder.lean`](Orgchem/QualitativeOrder.lean) | 碳正离子定性偏序集、单调能量充要刻画（`le_iff_forall_monotone_energy`）与冲突见证反转 |
| [`Orgchem/Symmetry.lean`](Orgchem/Symmetry.lean) | 分子图同构 `MolEquiv`、重原子自同构轨道计数与 $^{13}\text{C}$ NMR 异构体筛选 |
| [`Orgchem/Stereochem.lean`](Orgchem/Stereochem.lean) | $S_4$ 四面体置换奇偶性、CIP 推导的 $S_N2$ 翻转、优先级反转边界与 NGP 几何恢复 |
| [`Orgchem/ProtectingGroups.lean`](Orgchem/ProtectingGroups.lean) | 试剂 × 官能团正交性矩阵与结构化多步路线审计器 `auditRoute` |
| [`Orgchem/Tactics.lean`](Orgchem/Tactics.lean) | 结构化诊断 `diagnoseInvalidMoleculeIssues` 与带错误定位的 `chem_valid` 自定义 tactic |
| [`Orgchem/IHD.lean`](Orgchem/IHD.lean) | 不饱和度（IHD）公式与 `ihd2_eq_twice_rings_plus_pi` 图论证明 |
| [`Orgchem/Baldwin.lean`](Orgchem/Baldwin.lean) | Baldwin 3–7 元环 `exo`/`endo` × `tet`/`trig`/`dig` 成环规则 |
| [`Orgchem/CIP.lean`](Orgchem/CIP.lean) | Cahn-Ingold-Prelog 优先规则（含重键虚原子展开）与手性中心检测 |
| [`Orgchem/Retrosynthesis.lean`](Orgchem/Retrosynthesis.lean) | 带保护基正交性约束的多步 BFS 合成路线规划器与可靠性证明 |
| [`Orgchem/MassSpec.lean`](Orgchem/MassSpec.lean) | 标称分子量计算与全元素通用质谱“氮律”（`nitrogen_rule`）证明 |
| [`Orgchem/Resonance.lean`](Orgchem/Resonance.lean) | $\sigma$ 骨架不变式、共振结构等价关系 `ResonanceEquiv` 与守恒定理 |
| [`Orgchem/Aromaticity.lean`](Orgchem/Aromaticity.lean) | 分子图 4–7 元共轭环扫描、Hückel/Baird 芳香性分类与对偶定理 |

## 目录结构

```text
orgchem/
├── lakefile.toml               # 包配置、testDriver 与 example 库定义
├── lean-toolchain              # Lean 4.36.0 工具链锁定
├── Orgchem.lean                # 库根导出模块
├── Main.lean                   # 完整演示程序与 check-smiles CLI
├── Orgchem/                    # 核心形式化化学内核
│   ├── Molecule.lean
│   ├── Substructure.lean
│   ├── ArrowPush.lean
│   ├── Smiles.lean
│   ├── SmilesExamples.lean
│   ├── Pericyclic.lean
│   ├── Redox.lean
│   ├── QualitativeOrder.lean
│   ├── Symmetry.lean
│   ├── Stereochem.lean
│   ├── ProtectingGroups.lean
│   ├── Tactics.lean
│   ├── IHD.lean
│   ├── Baldwin.lean
│   ├── CIP.lean
│   ├── Retrosynthesis.lean
│   ├── MassSpec.lean
│   ├── Resonance.lean
│   ├── Aromaticity.lean
│   └── Reactions/Grignard.lean
├── tutorial/                   # Mathematics in Lean 风格分章教程（C01–C04）
│   ├── Tutorial.lean
│   ├── C01_Molecules_and_Validity/
│   ├── C02_Mechanisms_and_Reactivity/
│   ├── C03_Symmetry_and_Stereochemistry/
│   └── C04_MetaChemistry_and_Synthesis/
├── example/                    # 按主题拆分的 16 个独立可编译示例库
├── test/Test.lean              # 编译期证明检查 + 运行时测试套件
└── docs/                       # 设计文档、定理目录与使用指南
```

## Roadmap

### Phase 1：基础化学内核与防幻觉原型（已完成）
- [x] **分子图与电子合法性**（`Orgchem.Molecule`）：`ValidMolecule` 判定、握手引理、总价电子守恒定理
- [x] **官能团子图匹配**（`Orgchem.Substructure`）：羟基、活泼氢、酮羰基、硅醚识别与诊断定位
- [x] **基元箭推法与机理守恒**（`Orgchem.ArrowPush`）：单步 `ArrowStep` 与多步 `Mechanism` 元素/电荷/电子/合法性守恒证明
- [x] **类型安全格式试剂检查**（`Orgchem.Reactions.Grignard`）：保护—加成—脱保护三步形式化验证
- [x] **编译期 SMILES 宏**（`Orgchem.Smiles`）：`mol!"..."` 编译期解析、隐式氢补全及芳香体系自动 Kekulé 化

### Phase 2：元化学、不变量与合成审计（已完成）
- [x] **周环反应元理论**（`Orgchem.Pericyclic`）：Woodward-Hoffmann ↔ Dewar-Zimmerman 等价定理与 `[4+2]`/`[2+2]` 环加成定则
- [x] **氧化态与不可达性证明**（`Orgchem.Redox`）：`totalOxidationState_eq_netCharge` 与氧化还原中性路线不可达性定理
- [x] **不饱和度与成环规则**（`Orgchem.IHD`、`Orgchem.Baldwin`）：`ihd2_eq_twice_rings_plus_pi` 与 Baldwin 3–7 元环规则
- [x] **定性偏序推理**（`Orgchem.QualitativeOrder`）：无参数能量单调性定理与冲突效应 `incomparable` 保留
- [x] **图同构与立体化学**（`Orgchem.Symmetry`、`Orgchem.Stereochem`）：$^{13}\text{C}$ NMR 自同构等价计数、$S_N2$ 瓦尔登翻转与 NGP 双翻转保持
- [x] **保护基正交性审计与工程化**（`Orgchem.ProtectingGroups`、`Orgchem.Tactics`）：多步合成路线审计器、`chem_valid`、`check-smiles` CLI、独立示例库与自动化 `lake test` 套件

### Phase 3：共振平均、完整立体化学与自动化策略（进行中）
- [x] **离域芳香键级与共振等价**（`Orgchem.Symmetry.delocalizedCarbon13NMRSignals`）：自动识别 5/6 元芳香环并赋予共振平均键级，精确算出吡啶（3）、苯酚（4）、吡咯（2）、甲苯（5）的 $^{13}\text{C}$ NMR 信号数
- [x] **CIP 优先规则与手性中心识别**（`Orgchem.CIP`）：形式化原子序数与重键虚原子展开规则，自动识别 `C(Br)(Cl)F`、甘油醛、2-丁醇的手性中心
- [x] **SMILES `@`/`@@` 与 `/`/`\` 立体解析**（`Orgchem.Smiles.parseSmilesStereo`）：支持四面体 `@`/`@@` 标记与基于 CIP 优先规则的烯烃 `E`/`Z` 构型推断
- [ ] **专用化学证明策略**：基于 Lean 4 `MetaM`/`TacticM` 实现自动 `arrow_push` 与带定位报错的 `chem_valid` 自定义 tactic

### Phase 4：逆合成规划闭环与外部生态对接（进行中）
- [x] **可验证合成路线搜索**（`Orgchem.Retrosynthesis.planSynthesisRoute`）：基于保护基正交矩阵做 BFS 搜索并证明 `planSynthesisRoute_sound`
- [x] **JSON CLI 验证接口**（`lake exe orgchem check-smiles-json`）：输出结构化 JSON 供 Python / LLM 验证闭环使用
- [ ] **扩展人名反应与逆合成库**：覆盖常见 C–C 键形成（Aldol、Wittig、交叉偶联）与官能团互变（FGI）前提约束

### Phase 5：共振/互变异构、波谱解析深化与反应网络（进行中）
- [x] **共振结构等价类**（`Orgchem.Resonance`）：基于 `ArrowStep` + `SameSigmaSkeleton` 证明共振等价关系对元素、净电荷、总价电子与 $\sigma$ 骨架的守恒
- [x] **质谱氮律（Nitrogen Rule）形式化证明**（`Orgchem.MassSpec.nitrogen_rule`）：基于 `even_valence_minus_charge` 严格证明中性闭壳分子中“标称分子量为奇数 ↔ 氮原子数为奇数”
- [x] **正交合成步骤可交换性**（`example/ResonanceDemo.lean`）：验证正交位点修饰步骤的顺序可交换合流性
- [x] **分子图 Hückel / Baird 芳香性自动判定**（`Orgchem.Aromaticity`）：直接从分子图扫描 4–7 元及 9–10 元稠环共轭环并计数 $\pi$ 电子，自动判定苯、吡啶、吡咯、$\text{Cp}^-$、䓬阳离子（$6\pi$）、萘/吲哚（$10\pi$ 芳香）与环丁二烯（基态反芳香 / Baird 激发态芳香）
- [ ] **酮-烯醇互变异构**：形式化质子迁移互变关系与异构体等价归类
- [ ] **$^1\text{H}$ NMR 裂分与 COSY/HMBC 异构体唯一性证明**：引入 $^1\text{H}$ 化学等价组、$n+1$ 多重峰裂分规则及图距离约束，实现未知物结构的“存在且唯一”形式化证明
- [ ] **氧化还原经济性下界与 CRNT**：在 `Retrosynthesis` 中证明最小氧化还原往返下界与反应网络自催化循环判定

### Phase 6：超分子拓扑、交互教学与 AI4Science 评测（探索中）
- [ ] **超分子机械键拓扑验证**：用链环数（Linking Number）等离散拓扑不变量形式化索烃与轮烷的互锁条件，验证“穿线—关环”策略是否真正锁死
- [ ] **Organic Mechanism Game**：仿照 *Natural Number Game* 构建交互式有机反应机理通关关卡，实时编译反馈电子推动与立体翻转正误
- [ ] **机理与合成树可视化导出**：将 `auditRoute`、`planSynthesisRoute` 与 `ArrowStep` 路径导出为 Mermaid / SVG 流程图
- [ ] **LLM 防幻觉基准与混合定性—定量接口**：封装 `check-smiles-json` 开展逆合成幻觉拦截评测，并在偏序 `incomparable` 冲突分支处桥接外部 xTB / DFT 求解器

## 文档导航

- [动手教程（docs/tutorial.md）](docs/tutorial.md) — *Mathematics in Lean* 风格 4 章分章教程，配套可编译目录 [`tutorial/`](tutorial/Tutorial.lean)
- [架构设计说明（docs/architecture.md）](docs/architecture.md) — 形式化边界、六层架构图与纯 Lean 4 工程决策
- [定理与规则目录（docs/theorems.md）](docs/theorems.md) — 全仓核心定义、守恒定理与可判定实例索引
- [使用与开发指南（docs/guide.md）](docs/guide.md) — SMILES 支持语法、CLI 集成、`lake test` 与扩展规范
