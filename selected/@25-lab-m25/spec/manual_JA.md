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

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C65_chainFreeWord   ·   4637   ·   ChainTable.chainFreeWord

C65_chainHitWord   ·   4637   ·   ChainTable.chainHitWord

C65_chainJoinWord   ·   4637   ·   ChainTable.chainJoinWord
