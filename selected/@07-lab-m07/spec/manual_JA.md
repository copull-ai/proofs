# 受取量の厳密なしきい値

累積値の正の変化分がしきい値を超えた時だけ通知します。

## 操作

しきい値の直前、一致、直後を順に試します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

3から8への増分5は制限5に等しく、9に達した時に通知します。

## 前提

始値と終値は同じ尺度の非負数です。

## 限界

カウンタの周回や途中の変化は記録しません。

## 引数の順序と幅

B57_received64 → lesson_b57_received64(initial u64, final u64) → u64

B57_surpass64 → lesson_b57_surpass64(initial u64, final u64, limit u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

B57_received64   ·   4637   ·   PrimeLedger.received64

B57_surpass64   ·   5733   ·   PrimeLedger.surpass64
