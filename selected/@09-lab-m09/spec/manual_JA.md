# 偶奇を保つ集約

偶数の印を論理積でまとめ、数値側には大きい方を残します。

## 操作

数を二つ選び、それぞれの下位ビットから印を求めます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

8と9では共通の偶数印は0で、最大値は9です。

## 前提

真を1、偽を0で渡します。

## 限界

最大値だけから最小公倍数は得られません。

## 引数の順序と幅

C66_lcmBothWord → lesson_c66_lcmBothWord(old u64, flag u64) → u64

C66_lcmEvenWord → lesson_c66_lcmEvenWord(value u64) → u64

C66_lcmUpperWord → lesson_c66_lcmUpperWord(left u64, right u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C66_lcmBothWord   ·   4637   ·   LcmMonitor.lcmBothWord

C66_lcmEvenWord   ·   69648   ·   LcmMonitor.lcmEvenWord

C66_lcmUpperWord   ·   4637   ·   LcmMonitor.lcmUpperWord
