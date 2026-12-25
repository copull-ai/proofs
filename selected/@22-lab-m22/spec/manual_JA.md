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

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

S61_flip   ·   69648   ·   CircuitMeter.flip

S61_same   ·   4637   ·   CircuitMeter.same

S61_sum   ·   4637   ·   CircuitMeter.sum

S62_equal   ·   4637   ·   CubeMeter.equal

S62_opp   ·   69648   ·   CubeMeter.opp

S62_trit   ·   69648   ·   CubeMeter.trit
