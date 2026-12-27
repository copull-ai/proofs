# 二列の連番と逆引き

二つの31項列を一つの番号にまとめ、列と元の添字を復元します。

## 操作

31と32を逆引きし、境界で添字が戻ることを確認します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

第2列の先頭は1に31を加えた32です。

## 前提

添字は1から31、列は0または1です。

## 限界

番号0は無効です。列だけで有効性は判定できません。

## 引数の順序と幅

C68_arcBaseWord → lesson_c68_arcBaseWord(k u64) → u64

C68_arcGoalWord → lesson_c68_arcGoalWord(k u64) → u64

C68_arcLeftWord → lesson_c68_arcLeftWord(k u64) → u64

C68_arcRightWord → lesson_c68_arcRightWord(k u64) → u64

C69_pairIndexWord → lesson_c69_pairIndexWord(code u64) → u64

C69_pairKeyWord → lesson_c69_pairKeyWord(index u64, side u64) → u64

C69_pairSwapWord → lesson_c69_pairSwapWord(code u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C68_arcBaseWord   ·   69648   ·   PowerArc.arcBaseWord

C68_arcGoalWord   ·   69648   ·   PowerArc.arcGoalWord

C68_arcLeftWord   ·   69648   ·   PowerArc.arcLeftWord

C68_arcRightWord   ·   69648   ·   PowerArc.arcRightWord

C69_pairIndexWord   ·   69648   ·   PowerClassification.pairIndexWord

C69_pairKeyWord   ·   4637   ·   PowerClassification.pairKeyWord

C69_pairSwapWord   ·   69648   ·   PowerClassification.pairSwapWord
