# 渦度の一歩先の倍化境界

二つの観測値から、許された次の値がすべて現在の2倍以内に収まる条件を調べます。

## 試す順序

正の q は q−1 として渡します。同じ q の下で各 hW と過去の最大値を比較して大きい方を保持します。

POSIX 環境で ISO C99 コンパイラを用意し（Python 不要）、展開先で ./verify.sh を実行します。実験は保存してある例と追加の境界値を検算します。ホストでの再検算に Lean は不要です。

## 確かめる例

W=4、q=12 で h=3 なら上限の分子は96。h=4 では112となり、2Wの分子96を超えます。

## 成立条件

同時に観測した二つの絶対値の最大を W とします。非負整数の分子 z≤qW+hW² のすべてで z≤2qW となる条件は hW≤q です。z は q の倍数に限りません。

## 範囲の外

二地点で空間全体の最大値を捕らえる保証はありません。成長上限は仮定です。流体の特異性は判定しません。

## 関数と入力順

各入力と出力は符号なし整数。数値はビット幅。括弧内は引数の順序。

growthWord → copull_vortex_growth(omega u8, step u8, scale_minus_one u16) → u32

maximumWord → copull_vortex_maximum(x u8, y u8) → u8

observeWord → copull_vortex_observe(peak u16, omega u8, step u8) → u16

safeWord → copull_vortex_safe(peak u16, scale_minus_one u16) → u8

## 数値の根拠

Lean 4.36.0 の原本と対象宣言は proof/ にあります。記載した前提を満たすときの数値を扱います。配布 C99 との一致を試した範囲は receipts/ に示します。命令模型の表は生成 C の入口ごとに別々にリンクした像の列別最大です。実機所要時間や連続体への収束は含みません。

Lean 4.36.0  ·  VortexClock  ·  51 定数
