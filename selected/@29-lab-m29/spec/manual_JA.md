# 二つの観測から三つの結果へ

最初の観測が0なら二つ目を区別せず、残る場合だけ0と非ゼロを分けます。

## 操作

4通りのゼロと非ゼロの組で出力を列挙します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

0,0 と0,1はともに0です。1,0は1、1,1は2です。

## 前提

観測の順序を固定し、出力には0、1、2を使います。

## 限界

各観測の大きさや履歴全体は復元できません。

## 引数の順序と幅

C63_echoReadWord → lesson_c63_echoReadWord(hi u64, lo u64) → u64

C63_echoShareWord → lesson_c63_echoShareWord(left u64, right u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

C63_echoReadWord   ·   4637   ·   OrderedMonitor.echoReadWord

C63_echoShareWord   ·   4637   ·   OrderedMonitor.echoShareWord
