# 切替点と残り距離

二つの位置が違う時だけ標識を立て、絶対差を一度に使い切ります。

## 操作

始点と終点を交換し、差が同じで到着点だけが変わることを確認します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

9から4への距離は5です。9から5を引くと4に着きます。

## 前提

位置は非負の64ビット整数です。倍増の可否は別の出力で判定します。

## 限界

到達時間や速度を表す更新ではありません。

## 引数の順序と幅

R70_changes → lesson_r70_changes(before u64, after u64) → u64

R70_gap → lesson_r70_gap(x u64, y u64) → u64

R70_ready → lesson_r70_ready(position u64) → u64

R70_spend → lesson_r70_spend(x u64, y u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

R70_changes   ·   4637   ·   Erdos_231.Cube.changes

R70_gap   ·   4637   ·   Erdos_231.Cube.gap

R70_ready   ·   69648   ·   Erdos_231.Cube.ready

R70_spend   ·   4637   ·   Erdos_231.Cube.spend
