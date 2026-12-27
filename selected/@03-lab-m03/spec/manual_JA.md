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

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

B53_fits64   ·   5733   ·   TwinLink.fits64

B53_insert64   ·   5733   ·   TwinLink.insert64

B53_level64   ·   5733   ·   TwinLink.level64

B54_cost64   ·   4637   ·   SingleMeter.cost64

B54_flag64   ·   4637   ·   SingleMeter.flag64
