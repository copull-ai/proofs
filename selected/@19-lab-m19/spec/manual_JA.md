# 七進桁を一つ足す

桁の有効性と距離条件を別に判定してから一語の値を更新します。

## 操作

既存値を7倍し、検査済みの桁を加えます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

既存値5に桁6を足すと41になります。桁7は無効です。

## 前提

桁は0から6です。距離の許容域は2から5です。

## 限界

積和が語幅を超えた後に元の桁列を一意に戻すことはできません。

## 引数の順序と幅

S60_digit → lesson_s60_digit(x u64) → u64

S60_disjoint → lesson_s60_disjoint(distance u64) → u64

S60_encode → lesson_s60_encode(x u64, digit u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

S60_digit   ·   69648   ·   SignalMeter.digit

S60_disjoint   ·   69648   ·   SignalMeter.disjoint

S60_encode   ·   4637   ·   SignalMeter.encode
