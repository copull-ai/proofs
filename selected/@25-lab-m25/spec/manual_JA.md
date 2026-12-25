# しきい値に一度でも達したか

不足量と到達印を同時に観測し、最初の到達以降は印を保ちます。

## 操作

しきい値に等しい値の直後に、それより小さな値を入れます。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

しきい値7で7を読むと印は1です。次の値が6でも履歴は1です。

## 前提

履歴は0で初期化し、更新には0か1の到達印を使います。

## 限界

時刻や到達回数は一ビットから復元できません。

## 引数の順序と幅

C65_chainFreeWord → lesson_c65_chainFreeWord(threshold u64, score u64) → u64

C65_chainHitWord → lesson_c65_chainHitWord(threshold u64, score u64) → u64

C65_chainJoinWord → lesson_c65_chainJoinWord(seen u64, hit u64) → u64

## 照合の範囲

研究用の自作教材です。下の数は保存した原本由来の生成 C とこの実験の C99、任意精度整数を比較した入力組数です。重複は関数ごとに除きました。手元での再実行は後二者を別の有限標本で比べます。proof/ に証明原本、receipts/originals.json に2画像分の Lean 4.36 全定数照合記録を収めました。原本の証明と、この実験用 C99 の標本比較は別の検査です。

C65_chainFreeWord   ·   4637   ·   ChainTable.chainFreeWord

C65_chainHitWord   ·   4637   ·   ChainTable.chainHitWord

C65_chainJoinWord   ·   4637   ·   ChainTable.chainJoinWord
