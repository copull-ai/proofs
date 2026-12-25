# 商の16ビット境界

商を計算せず、16ビットに入るかを積との比較で判定します。

## 操作

選んだ除数の65536倍の直前と直後を試します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

除数3では196607は通り、196608は拒否されます。

## 前提

除数は1以上、2の32乗以下です。総量は非負です。

## 限界

除数0と上限超過は拒否します。単独の乗算入口は語の下位だけを返します。

## 引数の順序と幅

S56_fitProduct → lesson_s56_fitProduct(factor u64, digit u64) → u64

S56_validQuot → lesson_s56_validQuot(total u64, divisor u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

S56_fitProduct   ·   4637   ·   PrimeReadout.fitProduct

S56_validQuot   ·   4637   ·   PrimeReadout.validQuot
