# Truncated Complete Mappings in Carryless Arithmetic (Lean 4)

[![Lean 4 & Z3 Verification](https://github.com/yasuakitorimaru/truncated-complete-mappings-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/yasuakitorimaru/truncated-complete-mappings-lean4/actions/workflows/ci.yml)

Z3 による計算機実験で未整理の性質を探索し、予想の立案から純粋な Lean 4（外部ライブラリなし、`sorry` ゼロ）での機械検証までを一貫して完了したケーススタディのリポジトリである。

LLM に探索と証明の骨格を出させ、正しさの採否を Lean 4 カーネルの機械検証に委ねる手順を、初等組合せ論の具体的な題材で実証している。

## 扱う問題

自然数 `n` に対し、`{0, 1, ..., n - 1}` 上の置換（全単射） `f` が次の 2 条件を満たすとき、本リポジトリではこれを **切り詰め XOR 完全写像**（`XorCompleteMapping n`）と呼ぶ。

1. すべての `i < n` について、ビット排他的論理和 `i ^^^ f(i)` が `n` 未満に収まる。
2. 写像 `i ↦ i ^^^ f(i)` もまた `{0, 1, ..., n - 1}` 上の全単射になる。

`n = 2^k` のときは `{0, ..., 2^k - 1}` が XOR について閉じた有限群 $(\mathbb{Z}/2\mathbb{Z})^k$ をなすため、`n ≠ 2` で常に存在することが古典的に知られている[^hall]。
一方、`n` が 2 のべき乗でないとき（`n = 12` や `n = 20` など）は、`i ^^^ j ≥ n` と範囲外にはみ出す組が生じるため、群論の定理をそのまま適用できない。

[^hall]: 有限群における完全写像の存在は Marshall Hall Jr. (1952) および Hall and Paige (1955) によって定式化された。

## 機械検証済みの定理

すべて Lean 4.29.1 標準ライブラリのみ（Mathlib 不使用、`sorry` ゼロ、標準公理のみ）で証明している。

### 1. 2 進 XOR の完全特徴づけ（`xor_complete_mapping_iff`）

任意の自然数 `n` について、`XorCompleteMapping n` が存在するための必要十分条件は次である。

```lean
theorem xor_complete_mapping_iff (n : Nat) :
    Nonempty (XorCompleteMapping n) ↔ n = 0 ∨ n = 1 ∨ 4 ∣ n
```

- **必要性**（[XorNecessity.lean](TruncatedCompleteMappings/XorNecessity.lean)）：全要素の XOR 和が 0 になる条件から、`n = 0`, `n = 1`, `4 ∣ n` 以外を除外する。
- **構成的十分性**（[MatchedCover.lean](TruncatedCompleteMappings/MatchedCover.lean), [Lifting.lean](TruncatedCompleteMappings/Lifting.lean)）：2 進再帰による `{1, ..., 3m}` の 2-正則 XOR 三つ組被覆（`buildMatchedPairs_spec`）と、`{0, 1, 2, 3}` の 3 通りの直交ペア分割を用いた 2-to-4 リフティング補題（`liftOrderedTriples`）により、すべての `4k` に対して計算可能な置換 `constructXorCMFourMul` を構成する。

### 2. 3 進キャリーなし加算の相転移境界（`Base3Obstruction.lean`）

ビット XOR（各桁の mod 2 加算）を 3 進数の桁ごとの mod 3 加算（`base3Add`）へ置き換えた **切り詰め 3 進完全写像**（`Base3CompleteMapping n`）では、2 進の場合と対照的な空白区間が生じる。

```lean
theorem base3_divisible_by_three {n : Nat} (hn : n ≥ 2) (M : Base3CompleteMapping n) :
    3 ∣ n

theorem base3_phase_transition_bound {k n : Nat}
    (hlo : 3 ^ k < n) (hhi : n < 3 ^ (k + 1)) (M : Base3CompleteMapping n) :
    4 * n ≥ 9 * 3 ^ k
```

2 進 XOR では 4 の倍数がすべて解を持つが、3 進では `3^k < n < (9/4) * 3^k`（各桁区間の下側 62.5% 超）に解が一切存在しない。
Z3 および局所探索による実験では、`n = 18` は解なし（`n = 21` は解あり）、`n = 54, 57, 60` は解なし（`n = 63` は解あり）、`n = 180` は解なし（`n = 183` は解あり）となり、下界 `9/4 * 3^k` が実験範囲でタイトであることも確認している。

## 既知結果との境界と新規性の扱い

本リポジトリの結果を誇張せず位置づけるため、Web 検索、OEIS、MathOverflow、arXiv の調査結果をそのまま記す。

- **既知の部分**：`n = 2^k` の群論版（Marshall Hall 1952, Hall and Paige 1955, Codeforces 1168E）、および連番 XOR 和が 0 になる必要条件。
- **調査範囲で未登録だった部分**：非 2 冪を含む一般の `{0, ..., n - 1}` 上の完全特徴づけと明示構成、3 進の `9/4 * 3^k` 相転移境界、解の個数列（`1, 0, 0, 8, 0, 0, 0, 384, ...`）、3 進の解存在列（`1, 3, 9, 21, 24, 27, 63, ...`）。
- **留保事項**：Web 検索および OEIS で該当が見つからないことは、世界中の文献や問題集に一切存在しないことの証明ではない。本リポジトリの主眼は「世界初の大定理」の主張ではなく、**計算機探索（Z3）から Lean 4 の `sorry` ゼロ形式検証までを LLM 協働で完結させた再現可能な実証**にある。

## 再現手順

### 1. Stage 1：Z3 と Python による実験探索

```bash
python3 experiments/explore.py
```

2 進の解の個数（`n = 1..8`）、Z3 による 2 進および 3 進の SAT/UNSAT 探索表、構成アルゴリズムの検算（`n = 4, 8, ..., 400`）を再現する。

### 2. Stage 2：Lean 4 による全定理の機械検証

```bash
lake build
```

ビルド時に [TruncatedCompleteMappings.lean](TruncatedCompleteMappings.lean) の `#print axioms` が実行され、全 4 定理が標準公理 `[propext, Classical.choice, Quot.sound]` のみに依存することを確認できる。

### 3. Stage 3：証明項から具体的な置換を実行出力

```bash
lake env lean examples/VerifyDemo.lean
```

Lean 4 の証明済み関数 `constructXorCMFourMul` を直接評価し、`n = 4, 8, 12, 20` における `(i, f(i), i ^^^ f(i))` の対応表を出力する。

## ファイル構成

| パス | 役割 |
|---|---|
| [experiments/explore.py](experiments/explore.py) | Z3 探索、小規模全数カウント、構成アルゴリズム検算スクリプト |
| [TruncatedCompleteMappings/Basic.lean](TruncatedCompleteMappings/Basic.lean) | 基本定義（`XorCompleteMapping`, `Base3CompleteMapping`, `base3Add`）と有限全単射ユーティリティ |
| [TruncatedCompleteMappings/XorNecessity.lean](TruncatedCompleteMappings/XorNecessity.lean) | 2 進 XOR の必要性（`n = 0 ∨ n = 1 ∨ 4 ∣ n`）とビット分割補題 |
| [TruncatedCompleteMappings/MatchedCover.lean](TruncatedCompleteMappings/MatchedCover.lean) | `{1, ..., 3m}` の 2-正則 XOR 三つ組被覆（`buildMatchedPairs_spec`） |
| [TruncatedCompleteMappings/Lifting.lean](TruncatedCompleteMappings/Lifting.lean) | 2-to-4 リフティング補題、計算可能構成 `constructXorCMFourMul`、主定理 `xor_complete_mapping_iff` |
| [TruncatedCompleteMappings/Base3Obstruction.lean](TruncatedCompleteMappings/Base3Obstruction.lean) | 3 進の 3 倍数制約と `4 * n ≥ 9 * 3 ^ k` 相転移境界 |
| [TruncatedCompleteMappings.lean](TruncatedCompleteMappings.lean) | ルートモジュールと `#print axioms` 検証 |
| [examples/VerifyDemo.lean](examples/VerifyDemo.lean) | `#eval` による具体例出力デモ |
| [docs/INTUITION.md](docs/INTUITION.md) | 数学の予備知識なしで仕組みを追える直感解説ガイド |
