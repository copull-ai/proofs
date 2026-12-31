# 二速度流束の保存と正値性

左右の分配量から密度、運動量、全エネルギーの収支と正の内部エネルギーを検算します。

## 試す順序

各速度 u=v,w の左右の分子は (a∓u)r(1,u,u²) です。更新先には左隣の右向きと右隣の左向きの寄与を加え、2a で割ります。

POSIX 環境で ISO C99 コンパイラを用意し（Python 不要）、展開先で ./verify.sh を実行します。実験は保存してある例と追加の境界値を検算します。ホストでの再検算に Lean は不要です。

## 確かめる例

a が4、重みが2、速度が3なら左右の質量分子は2と14、合計16です。

## 成立条件

比熱比3、時間幅と空間幅の比は 1/a。a>0 で二速度 0≤v<w≤a に同じ重み r>0 を使い、a+w<256 とします。第3成分は全エネルギーの2倍です。

## 範囲の外

時刻をまたぐ収支は三成分すべてが次の入力と一致する場合です。一般の音速制約や再量子化は別です。

## 関数と入力順

各入力と出力は符号なし整数。数値はビット幅。括弧内は引数の順序。

leftEnergy → copull_flux_west_energy(a u8, r u8, v u8) → u32

leftMass → copull_flux_west_mass(a u8, r u8, v u8) → u16

leftMomentum → copull_flux_west_momentum(a u8, r u8, v u8) → u32

rightEnergy → copull_flux_east_energy(a u8, r u8, v u8) → u32

rightMass → copull_flux_east_mass(a u8, r u8, v u8) → u16

rightMomentum → copull_flux_east_momentum(a u8, r u8, v u8) → u32

## 数値の根拠

Lean 4.36.0 の原本と対象宣言は proof/ にあります。記載した前提を満たすときの数値を扱います。配布 C99 との一致を試した範囲は receipts/ に示します。命令模型の表は生成 C の入口ごとに別々にリンクした像の列別最大です。実機所要時間や連続体への収束は含みません。

Lean 4.36.0  ·  SplitFlow  ·  143 定数
