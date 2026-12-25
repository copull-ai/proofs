# 倍増で失う一ビット

語を倍増し、失われた最上位ビットから元の値を求めます。

## 操作

0と2の63乗を別々に倍増し、記録したビットを見比べます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

この二入力はどちらも下位語が0で、最上位ビットだけが0と1に分かれます。

## 前提

入力は符号なし64ビット語で、倍増前に最上位ビットを読みます。

## 限界

下位語だけからは二つの候補を区別できません。

## 引数の順序と幅

S58_count → lesson_s58_count(length u64, position u64) → u64

S58_middle → lesson_s58_middle(speed u64, step u64) → u64

S58_tick → lesson_s58_tick(j u64) → u64

S58_top → lesson_s58_top(x u64) → u64

S58_turn → lesson_s58_turn(x u64) → u64

S58_undo → lesson_s58_undo(newpos u64, speed u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

S58_count   ·   4637   ·   RaceClock.count

S58_middle   ·   4637   ·   RaceClock.middle

S58_tick   ·   69648   ·   RaceClock.tick

S58_top   ·   69648   ·   RaceClock.top

S58_turn   ·   69648   ·   RaceClock.turn

S58_undo   ·   4637   ·   RaceClock.undo
