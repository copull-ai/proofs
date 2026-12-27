# 二値反転と三値の逆元

二値の補数と、三値で加法に関する逆元を取る操作を比較します。

## 操作

三値を先に検査し、逆元操作を二度実行します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

1と2は交換され、0は0のままです。二値補数では0が1になります。

## 前提

補数は0と1、三値の逆元は0から2の範囲で使います。

## 限界

範囲外の語には、二度適用して元に戻る性質を課しません。

## 引数の順序と幅

S61_flip → lesson_s61_flip(bit u64) → u64

S61_same → lesson_s61_same(left u64, right u64) → u64

S61_sum → lesson_s61_sum(left u64, right u64) → u64

S62_equal → lesson_s62_equal(a u64, b u64) → u64

S62_opp → lesson_s62_opp(x u64) → u64

S62_trit → lesson_s62_trit(x u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

S61_flip   ·   69648   ·   CircuitMeter.flip

S61_same   ·   4637   ·   CircuitMeter.same

S61_sum   ·   4637   ·   CircuitMeter.sum

S62_equal   ·   4637   ·   CubeMeter.equal

S62_opp   ·   69648   ·   CubeMeter.opp

S62_trit   ·   69648   ·   CubeMeter.trit
