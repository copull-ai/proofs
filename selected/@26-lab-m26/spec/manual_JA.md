# 平方根を使わない区間検査

次の整数の平方が境界を超えるかを、積が語幅を超す場合も含めて判定します。

## 操作

完全平方数の両隣で同じ候補を試します。

展開先で ./verify.sh を実行します。POSIX 環境と ISO C99 コンパイラのみで動作します（Python 不要）。u の後の数字は符号なしのビット幅です。

## 手計算

候補3なら次の平方は16です。境界15では通り、16では止まります。

## 前提

境界は1より大きく、候補は境界未満とします。

## 限界

下側の平方の条件は別です。この判定だけでは整数平方根は一意になりません。

## 引数の順序と幅

C59_wilsonAdvanceWord → lesson_c59_wilsonAdvanceWord(carry u64) → u64

C59_wilsonCursorWord → lesson_c59_wilsonCursorWord(bound u64, cursor u64) → u64

C60_rootSpanWord → lesson_c60_rootSpanWord(bound u64, radius u64) → u64

## 照合の範囲

下の件数は、保存した原本から生成した C、実験用 C99、整数の参照計算を比較した当時の記録です。重複する入力は関数ごとに除きました。手元では実験用 C99 と C99 の整数参照実装を別の有限標本で比較します。receipts/originals.json の Lean 4.36.0 の 2 件のモジュール照合は編集前の原本に対する記録です。証明は Lean 原本を対象とします。有限標本の比較だけで C99 の全入力における同値性は保証できません。

C59_wilsonAdvanceWord   ·   69648   ·   WilsonWords.wilsonAdvanceWord

C59_wilsonCursorWord   ·   4637   ·   WilsonWords.wilsonCursorWord

C60_rootSpanWord   ·   4637   ·   WilsonWords.rootSpanWord
