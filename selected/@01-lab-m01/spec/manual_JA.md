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

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

R70_changes   ·   4637   ·   Erdos231.Cube.changes

R70_gap   ·   4637   ·   Erdos231.Cube.gap

R70_ready   ·   69648   ·   Erdos231.Cube.ready

R70_spend   ·   4637   ·   Erdos231.Cube.spend
