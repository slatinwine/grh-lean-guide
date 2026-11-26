# 黎曼猜想 Lean 证明 · 本地验证报告（grh-lean 精简版）

## 结论

**在本机完整编译通过，五个定理均由 Lean 内核检查，公理集干净。**

目标为 Anthropic 研究项目 `lsernau/grh-lean` 的精简版（`grh-compact/`，约 7.6 万行 / 794 个 `.lean` 文件），是 Levent Alpöge 黎曼猜想 Lean 证明的短版重写，同时证明广义黎曼猜想（Dirichlet L 函数）。

## 验证结果

| 项目 | 结果 |
|---|---|
| 工具链 | Lean 4.35.0（commit `eb6cafb7`），Windows x86_64 |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679`，4409 个预编译 olean 经官方 cache 获取 |
| 源码完整性 | grh-lean 1627 文件 + Mathlib 9397 文件，全部 SHA 校验匹配官方 tree |
| 编译 | `Build completed successfully (9843 jobs)`，`build_exit=0`，耗时 4h13m，0 错误 |
| 编译产物 | 794 个源码 `.lean` → 794 个 `.olean` 一一对应 |
| 公理审计 | 五定理均只依赖 `[propext, Classical.choice, Quot.sound]` |
| `sorry` 检查 | 0（源码中 3 处 "admit" 均为英文注释用词） |

## 五个定理及其公理

`lake env` 下用 `PrintAxioms.lean` 实测，五个定理的公理依赖完全一致：

```
'riemannHypothesis'                          depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eq_zero_re'                     depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_ne_zero_of_half_lt_re'            depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re_of_isPrimitive'        depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `riemannHypothesis`：Mathlib 内建的 `RiemannHypothesis` 类型
- `riemannZeta_eq_zero_re`：ζ 函数非平凡零点实部均为 1/2
- `LFunction_ne_zero_of_half_lt_re`：Re(s) > 1/2 时 L(s,χ) ≠ 0
- `LFunction_eq_zero_re`：0 < Re(s) < 1 区间内 L(s,χ) 零点实部为 1/2
- `LFunction_eq_zero_re_of_isPrimitive`：本原 χ 的特例

这三个公理是 Lean 逻辑的合法基础（命题外延性、选择公理、商类型），**没有额外假设、没有 `sorryAx`**。

## 复现方式

工作目录：`riemann/grh-lean/grh-compact/`

```bash
# 环境（elan 已注册 local-4.35.0，本目录已设 override）
export PATH="$HOME/.elan/bin:$PATH" ELAN_NO_OVERRIDE_NOTICE=1

lake exe cache get          # 获取 Mathlib 预编译 olean（已完成）
lake build                  # 完整编译（已完成）

# 重新验证公理（见 verify_grh.sh）
LP=$(find .lake -type d -path '*/build/lib/lean' | paste -sd';' -)
LEAN_PATH="$LP" lean scripts/PrintAxioms.lean
```

关键文件：
- `build_full.log`：完整编译日志（9843 jobs，末尾 `Build completed successfully`）
- `verify_grh.sh`：公理 + sorry + olean 一键验证脚本
- `src/Statements.lean`：五定理的 Mathlib 类型声明（只 import Mathlib）
- `src/Main.lean`：五定理的证明入口

## 说明与边界

- 这是对 **Lean 证明** 的验证：确认代码在 Lean 内核下类型检查通过、定理陈述正确、公理集干净。它验证的是"证明的形式正确性"，不是对黎曼猜想数学真理的独立判定。
- 原版 17.5 万文件项目（alpo.ge）因本机 40GB 内存 / 8 核限制无法完整重放，已改用等价的精简版；此前对原版完成的官方 SHA256 校验、导出声明审计、审计日志核对等仍然有效（见 `README_本地验证.md`）。
- 编译缓存 17GB 已落地在 `.lake/`，后续增量编译无需重来。
