# 未訪問区間の計数

訪問済みの印で加算を止め、空きと差額を別に判定します。

## 操作

同じ区間を二度通し、二回目の入力に初回の標識を渡します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

長さ12の区間で寄与は順に12と0です。

## 前提

非ゼロを真とし、未訪問時だけ長さを加算します。

## 限界

訪問履歴を初期化する時点は呼び出し側が決めます。

## 引数の順序と幅

B53_fits64 → lesson_b53_fits64(source u64, sink u64, amount u64) → u64

B53_insert64 → lesson_b53_insert64(identical u64, edge u64, shared u64) → u64

B53_level64 → lesson_b53_level64(exchange u64, left u64, right u64) → u64

B54_cost64 → lesson_b54_cost64(seen u64, length u64) → u64

B54_flag64 → lesson_b54_flag64(at_meter u64, prior u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

B53_fits64   ·   5733   ·   TwinLink.fits64

B53_insert64   ·   5733   ·   TwinLink.insert64

B53_level64   ·   5733   ·   TwinLink.level64

B54_cost64   ·   4637   ·   SingleMeter.cost64

B54_flag64   ·   4637   ·   SingleMeter.flag64
