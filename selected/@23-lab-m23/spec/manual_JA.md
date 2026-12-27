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

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C62_areaRowWord   ·   4637   ·   TwoSquareEngine.areaRowWord

C62_areaTipWord   ·   69648   ·   TwoSquareEngine.areaTipWord
