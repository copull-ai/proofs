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

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

B58_payload64   ·   5733   ·   PowerRegisters.payload64

B58_spill64   ·   4637   ·   PowerRegisters.spill64

B59_payload64   ·   5733   ·   PowerRegisters.payload64

B59_reverse64   ·   5733   ·   PowerRegisters.reverse64
