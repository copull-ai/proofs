# 二項漸化式を逆に読む

二項の組を積と差で一歩更新し、片方を保持して前の組に戻します。

## 操作

同じ倍率で更新と逆算を順に実行します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

倍率3で組4,5は7,4となります。3と4の積から7を引くと5に戻ります。

## 前提

更新するのは位相2です。積と差は2の64乗を法とします。

## 限界

整数上の正値性や単調増加は主張しません。

## 引数の順序と幅

C61_vietaFirstWord → lesson_c61_vietaFirstWord(phase u64, scale u64, a u64, b u64) → u64

C61_vietaReverseWord → lesson_c61_vietaReverseWord(scale u64, a u64, b u64) → u64

C61_vietaSecondWord → lesson_c61_vietaSecondWord(phase u64, a u64, b u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

C61_vietaFirstWord   ·   14929   ·   VietaEngine.vietaFirstWord

C61_vietaReverseWord   ·   5733   ·   VietaEngine.vietaReverseWord

C61_vietaSecondWord   ·   5733   ·   VietaEngine.vietaSecondWord
