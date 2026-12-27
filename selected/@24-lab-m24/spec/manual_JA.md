# 連続二区間の境界

長さの和を持たずに時刻を二つの半開区間または終了に分類します。

## 操作

一つ目の終端と二つ目の終端に時刻を合わせます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

長さ3と5なら、時刻3は後半、8は終了です。

## 前提

長さは非負で時刻0から数えます。

## 限界

長さ0の区間には所属する時刻がありません。

## 引数の順序と幅

B49_order64 → lesson_b49_order64(first u64, second u64, t u64) → u64

B49_requested64 → lesson_b49_requested64(first u64, second u64, slot u64) → u64

B50_count64 → lesson_b50_count64(endpoint u64, count u64) → u64

B50_mirror64 → lesson_b50_mirror64(endpoint u64, position u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

B49_order64   ·   5733   ·   Frobenius.Transfer.order64

B49_requested64   ·   5733   ·   Frobenius.Transfer.requested64

B50_count64   ·   4637   ·   Frobenius.Transfer.Gaps.count64

B50_mirror64   ·   4637   ·   Frobenius.Transfer.Gaps.mirror64
