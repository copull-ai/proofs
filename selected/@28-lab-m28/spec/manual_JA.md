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

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C61_vietaFirstWord   ·   14929   ·   VietaEngine.vietaFirstWord

C61_vietaReverseWord   ·   5733   ·   VietaEngine.vietaReverseWord

C61_vietaSecondWord   ·   5733   ·   VietaEngine.vietaSecondWord
