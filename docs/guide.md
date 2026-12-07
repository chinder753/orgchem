# 使用与开发指南（User & Developer Guide）

## 1. SMILES 支持语法与 `mol!"..."` 编译期宏

在导入 `Orgchem` 或 `Orgchem.Smiles` 后，可直接使用 `mol!"..."` 编写分子常量，或调用 `parseSmilesStereo` 提取四面体与双键立体标记：

```lean
import Orgchem

def ethanol       := mol!"CCO"
def ketone        := mol!"CC(=O)CCO"
def protectedKet  := mol!"CC(=O)CCO[SiH3]"
def cyclohexanone := mol!"O=C1CCCCC1"
def carbanion     := mol!"[CH3-]"
def benzene       := mol!"c1ccccc1"
def pyrrole       := mol!"[nH]1cccc1"

-- 提取 @/@@ 与 E/Z 立体构型
#eval Orgchem.Smiles.parseSmilesStereo "F/C=C/F"
#eval Orgchem.Smiles.parseSmilesStereo "[C@H](Br)(Cl)F"
```

### 当前支持的 SMILES 子集

| 语法特性 | 示例 | 说明 |
| :--- | :--- | :--- |
| 有机常见元素 | `C, N, O, F, P, S, Cl, Br, I, Si, Mg, H` | 自动按标准中性价态补全隐式氢并分配孤对电子 |
| 键级符号 | `-`, `=`, `#` | 单键、双键、三键（省略时默认单键） |
| 支链与环闭合 | `CC(=O)C`, `O=C1CCCCC1` | 支持任意嵌套括号与 1–9 环闭合数字 |
| 多组分片段 | `A.B` | 重置连接前驱原子，支持在同一图内表示离散多分子 |
| 方括号原子 | `[CH3-]`, `[O-]`, `[NH4+]`, `[SiH3]`, `[nH]` | 显式指定氢个数与形式电荷 |
| 芳香原子 | `c, n, o, s` | 自动执行 Kekulé 完美匹配，升级交替双键并校验八隅体 |
| 四面体立体标记 | `[C@H](Br)(Cl)F`, `[C@@H](Br)(Cl)F` | 记录 `@`（`ccw`）与 `@@`（`cw`）手性标签，并通过 `inferRSConfigs` 推断 `(R)`/`(S)` 构型 |
| 双键顺反标记 | `F/C=C/F`, `F/C=C\F`, `Cl/C(F)=C/Br` | 结合 CIP 优先规则自动推断双键 `E`/`Z` 构型 |

> [!NOTE]
> `mol!"..."` 在 Lean 4 elaborator 阶段执行解析与 `ValidMolecule` 校验。若 SMILES 语法错误、无法 Kekulé 化或违反价层上限（如五价碳 `mol!"C(C)(C)(C)(C)C"`），编译阶段会直接报错。

## 2. 命令行验证接口（CLI）

可执行目标 `orgchem` 既可运行完整演示，也可作为外部脚本或大模型逆合成规划器的校验后端：

```bash
# 运行全部内核模块演示
lake exe orgchem

# 人类可读格式校验单条 SMILES 字符串
lake exe orgchem check-smiles "CC(=O)CCO"

# 结构化 JSON 格式校验（适合 Python / LLM 验证闭环）
lake exe orgchem check-smiles-json "F/C=C/F"
```

- **退出码**：合法 SMILES 返回 `0`；非法语法、无法 Kekulé 化或价键不合法返回 `1`。
- **JSON 输出字段**：

```json
{
  "valid": true,
  "smiles": "F/C=C/F",
  "formula": "C2H2F2",
  "nominal_mass": 64,
  "atoms": 6,
  "bonds": 5,
  "net_charge": 0,
  "ihd": 1,
  "carbon_os": 0,
  "nmr_13c_delocalized": 1,
  "aromaticity": "nonAromatic",
  "chiral_centers": [],
  "smiles_chiral_tags": [],
  "rs_configs": [],
  "ez_bonds": [{"u": 1, "v": 2, "config": "E"}],
  "diagnostics": [],
  "grignard_compatible": true,
  "grignard_message": ""
}
```

### Python / LLM 集成示例

```python
import json, subprocess

def verify_smiles(smiles: str) -> dict:
    proc = subprocess.run(
        ["lake", "exe", "orgchem", "check-smiles-json", smiles],
        capture_output=True, text=True, check=False,
    )
    return json.loads(proc.stdout.strip().splitlines()[-1])
```

## 3. 示例库与测试套件

### 运行测试

[`lakefile.toml`](../lakefile.toml) 已将 `orgchem_test`（源码 [`test/Test.lean`](../test/Test.lean)）注册为 `testDriver`：

```bash
lake test
```

测试套件包含两重验证：
1. **编译期定理检查**：通过 `by decide` / `by chem_valid` 验证 SMILES 解析、五价碳拒绝、箭推守恒、周环等价、氧化态不可达性、偏序比较、局域/离域 $^{13}\text{C}$ NMR 计数、$S_N2$ 翻转、保护基审计、Baldwin 规则、CIP 优先级、SMILES 立体构型、BFS 路线规划、质谱氮律、共振等价与 Hückel/Baird 芳香性。
2. **运行时断言**：37 项输入输出断言（含正反向测试与边界检查）。

### 构建全部 16 个示例模块与分章教程

```bash
lake build Tutorial
lake build GrignardDemo PericyclicDemo RedoxDemo PosetDemo SymmetryDemo StereochemDemo ProtectingGroupsDemo AromaticIHDDemo BaldwinDemo CIPDemo RetrosynthesisDemo ArrowPushDemo SmilesStereoDemo MassSpecDemo ResonanceDemo AromaticityDemo
```

| 示例文件 | 演示主题 |
| :--- | :--- |
| [`example/GrignardDemo.lean`](../example/GrignardDemo.lean) | 格式试剂保护—加成—脱保护三步验证 |
| [`example/ArrowPushDemo.lean`](../example/ArrowPushDemo.lean) | 可逆 `C=O` 箭推极化、`Mechanism` 守恒与超价进攻拒绝 |
| [`example/PericyclicDemo.lean`](../example/PericyclicDemo.lean) | Woodward-Hoffmann ↔ Dewar-Zimmerman 等价定理 |
| [`example/RedoxDemo.lean`](../example/RedoxDemo.lean) | 碳氧化态梯度与氧化还原中性不可达性证明 |
| [`example/PosetDemo.lean`](../example/PosetDemo.lean) | 碳正离子偏序比较与 `incomparable` 冲突保留 |
| [`example/SymmetryDemo.lean`](../example/SymmetryDemo.lean) | 显式图同构 `MolEquiv` 与 $^{13}\text{C}$ NMR 异构体唯一识别 |
| [`example/StereochemDemo.lean`](../example/StereochemDemo.lean) | $S_4$ 置换奇偶性推导 $S_N2$ 翻转、`SH⁻` 标号反常与 NGP 几何恢复 |
| [`example/ProtectingGroupsDemo.lean`](../example/ProtectingGroupsDemo.lean) | 三官能团底物正交保护路线审计 |
| [`example/AromaticIHDDemo.lean`](../example/AromaticIHDDemo.lean) | 芳香 SMILES Kekulé 化、离域 NMR 与 IHD 图论公式实例化 |
| [`example/BaldwinDemo.lean`](../example/BaldwinDemo.lean) | 3–7 元环 Baldwin 成环倾向定理 |
| [`example/CIPDemo.lean`](../example/CIPDemo.lean) | CIP 重键虚原子优先规则与手性中心识别 |
| [`example/SmilesStereoDemo.lean`](../example/SmilesStereoDemo.lean) | `@`/`@@` 与三取代烯烃 CIP 驱动 `E`/`Z` 解析 |
| [`example/RetrosynthesisDemo.lean`](../example/RetrosynthesisDemo.lean) | BFS 自动合成路线规划与 `planSynthesisRoute_sound` 证明 |
| [`example/MassSpecDemo.lean`](../example/MassSpecDemo.lean) | 标称分子量与通用质谱“氮律”证明 |
| [`example/ResonanceDemo.lean`](../example/ResonanceDemo.lean) | 甲酸根共振等价与正交/非正交步骤可交换性验证 |
| [`example/AromaticityDemo.lean`](../example/AromaticityDemo.lean) | 苯、吡啶、吡咯、$\text{Cp}^-$、䓬阳离子、环丁二烯 Hückel/Baird 芳香性 |
| [`tutorial/Tutorial.lean`](../tutorial/Tutorial.lean) | *Mathematics in Lean* 风格 4 章分章动手教程聚合入口 |

## 4. 扩展开发规范

1. **保持纯 Lean 4 零依赖**：不引入外部包，所有新谓词优先配备 `Decidable` 实例以支持 `by decide` / `by chem_valid`。
2. **零 `sorry` 约束**：所有引理与定理必须给出完整证明。
3. **内核归约友好**：需要被 `decide` 归约的递归函数应使用结构递归（或显式 `fuel : Nat`），并在核心检查逻辑中避免复杂字符串拼接。
4. **同步更新导出与测试**：新增 `Orgchem/*.lean` 模块后，在 [`Orgchem.lean`](../Orgchem.lean) 中 `import`，并在 [`example/`](../example/) 与 [`test/Test.lean`](../test/Test.lean) 中补充对应验证。
