# 一語加算の巻戻し

桁あふれを別に観測し、結果と既知の二つの入力から残りを復元します。

## 操作

最大語に1を加え、結果から第2項を逆算します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

最大語に1を足すと0になり、桁あふれは1です。

## 前提

和と逆演算は2の64乗を法とします。

## 限界

桁あふれの観測は最初の二語だけを対象にします。

## 引数の順序と幅

B58_payload64 → lesson_b58_payload64(x u64, y u64, carry u64) → u64

B58_spill64 → lesson_b58_spill64(x u64, y u64) → u64

B59_payload64 → lesson_b59_payload64(x u64, y u64, carry u64) → u64

B59_reverse64 → lesson_b59_reverse64(value u64, x u64, carry u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

B58_payload64   ·   5733   ·   PowerRegisters.payload64

B58_spill64   ·   4637   ·   PowerRegisters.spill64

B59_payload64   ·   5733   ·   PowerRegisters.payload64

B59_reverse64   ·   5733   ·   PowerRegisters.reverse64
