# 平方数の殻を数える

正方形を一段広げたときに増える格子点数と、その行の位置を求めます。

## 操作

連続する二つの平方数の差を手計算と比べます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

一辺3の正方形を4にすると、増加分は16から9を引いた7です。

## 前提

半径は非負、行位置は1始まりです。

## 限界

数学上の個数が64ビットを超えると出力は下位語です。

## 引数の順序と幅

C62_areaRowWord → lesson_c62_areaRowWord(r u64, m u64) → u64

C62_areaTipWord → lesson_c62_areaTipWord(radius u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

C62_areaRowWord   ·   4637   ·   TwoSquareEngine.areaRowWord

C62_areaTipWord   ·   69648   ·   TwoSquareEngine.areaTipWord
