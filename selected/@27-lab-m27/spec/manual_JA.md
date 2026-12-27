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

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C58_pellScaleWord   ·   4637   ·   PellReserve.pellScaleWord

C58_pellStepWord   ·   5733   ·   PellReserve.pellStepWord
