# 隣り合う二つの法

一語の差を二つの異なる法で観測し、最大語に対応する0を見分けます。

## 操作

引く数を0、もう一方を最大語にし、法を変えて比較します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

最大語から0を引くと、一語の減算では最大語のままです。小さい法では0です。

## 前提

一方の法は2の64乗、他方はその値から1を引いた数です。

## 限界

観測は差の代表元に限ります。入力の組そのものは特定できません。

## 引数の順序と幅

C64_duoMinusWord → lesson_c64_duoMinusWord(y u64, value u64) → u64

C64_duoPlusWord → lesson_c64_duoPlusWord(y u64, value u64) → u64

C64_duoUpperWord → lesson_c64_duoUpperWord(low u64, second u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C64_duoMinusWord   ·   4637   ·   CoupledFactor.duoMinusWord

C64_duoPlusWord   ·   4637   ·   CoupledFactor.duoPlusWord

C64_duoUpperWord   ·   4637   ·   CoupledFactor.duoUpperWord
