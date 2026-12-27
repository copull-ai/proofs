# 加算前の桁あふれ判定

残りの表現幅と第2項を比較し、加算前に上限超過を判定します。

## 操作

一方を最大語に固定し、他方を0から1へ切り替えます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

最大語に0を加える場合は印が0、1を加える場合は印が1です。

## 前提

両入力は同じ幅の符号なし64ビット整数です。

## 限界

符号付きオーバーフローや複数語の伝搬は含みません。

## 引数の順序と幅

R72_addAlarm → lesson_r72_addAlarm(x u64, y u64) → u64

R72_nonzero → lesson_r72_nonzero(value u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

R72_addAlarm   ·   4637   ·   Crystal.IntegerComplexity.Channels.addAlarm

R72_nonzero   ·   69648   ·   Crystal.IntegerComplexity.Channels.nonzero
