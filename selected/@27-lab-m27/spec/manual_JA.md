# 上位語の候補を一歩進める

二つの32ビット部分語を持つ値に対し、上位側の候補を1段だけ更新します。

## 操作

上位部分を固定し、下位の値を0から最大まで変えて採否を比較します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

上位語3の入力では、2から1進む候補を許し、2進む候補を戻します。

## 前提

候補和は32ビットに入るとき、上位半分の大小と解釈できます。

## 限界

候補を順序どおり作る責務は呼出し側にあります。

## 引数の順序と幅

C58_pellScaleWord → lesson_c58_pellScaleWord(x u64, factor u64) → u64

C58_pellStepWord → lesson_c58_pellStepWord(x u64, prior u64, increment u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

C58_pellScaleWord   ·   4637   ·   PellReserve.pellScaleWord

C58_pellStepWord   ·   5733   ·   PellReserve.pellStepWord
