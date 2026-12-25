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

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

R72_addAlarm   ·   4637   ·   Crystal.IntegerComplexity.Channels.addAlarm

R72_nonzero   ·   69648   ·   Crystal.IntegerComplexity.Channels.nonzero
