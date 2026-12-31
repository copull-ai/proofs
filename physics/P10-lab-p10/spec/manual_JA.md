# 膨張扇と真空の境界

等エントロピー流の二つの特性を同じ位置で読み、密度がゼロになる境界を求めます。

## 試す順序

時刻 t>0 に位置 x を [ta,tb] と [tc,td] にそれぞれ切り詰め、A,B とします。密度は (B−A)/(2t)、速度は (A+B)/(2t) で、関数は分子を返します。

POSIX 環境で ISO C99 コンパイラを用意し（Python 不要）、展開先で ./verify.sh を実行します。実験は保存してある例と追加の境界値を検算します。ホストでの再検算に Lean は不要です。

## 確かめる例

1から4と4から7の扇は、時刻3、位置12で一致し、密度は0です。

## 成立条件

圧力は密度の三乗の3分の1。t>0 で非負の扇端 a≤b、c≤d に a<c、b<d を課します。標本位置 x も非負です。

## 範囲の外

結論は扇の標本と条件を満たす特性に限ります。弱解一般の存在や一意性、真空の速度の一意性、扇端の微分可能性は扱いません。

## 関数と入力順

各入力と出力は符号なし整数。数値はビット幅。括弧内は引数の順序。

densityWord → copull_fan_density(a u16, b u16) → u16

lowerWord → copull_fan_lower(lower u16, x u16) → u16

scaleWord → copull_fan_scale(t u8, invariant u8) → u16

slopeWord → copull_fan_slope(a u16, b u16) → u8

upperWord → copull_fan_upper(upper u16, x u16) → u16

velocityWord → copull_fan_velocity(a u16, b u16) → u32

## 数値の根拠

Lean 4.36.0 の原本と対象宣言は proof/ にあります。記載した前提を満たすときの数値を扱います。配布 C99 との一致を試した範囲は receipts/ に示します。命令模型の表は生成 C の入口ごとに別々にリンクした像の列別最大です。実機所要時間や連続体への収束は含みません。

Lean 4.36.0  ·  Isentrope  ·  83 定数
