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

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

B49_order64   ·   5733   ·   Frobenius.Transfer.order64

B49_requested64   ·   5733   ·   Frobenius.Transfer.requested64

B50_count64   ·   4637   ·   Frobenius.Transfer.Gaps.count64

B50_mirror64   ·   4637   ·   Frobenius.Transfer.Gaps.mirror64
