# Level 2 S-function / Simulationsblock / シミュレーションブロック

    sf_wg_choose   uint32[4] -> uint32[1]

In `src`, use a C99 MEX toolchain for offline simulation. For input words `a, b, x, y`, the output is `x` if `a = b` and `y` otherwise.
The block uses direct feedthrough, inherits the sample time and has no internal state. Add a delay on feedback. Earlier tests used simulated integer callbacks. Simulink and hardware remain untested.

Verwenden Sie in `src` eine C99-MEX-Werkzeugkette für die Offline-Simulation. Bei den Eingabewörtern `a, b, x, y` liefert der Ausgang `x` für `a = b` und sonst `y`.
Der Baustein hat direkten Durchgriff, erbt die Abtastzeit und hat keinen internen Zustand. Rückführungen benötigen eine Verzögerung. Frühere Tests verwendeten simulierte Rückrufe für Ganzzahlen. Simulink und Hardware sind ungeprüft.

`src` で C99 対応の MEX を使い、オフラインで模擬します。入力は `a, b, x, y` の順に 4 語です。`a = b` なら `x`、それ以外は `y` を 1 語出力します。
直達で動作し、周期は継承します。内部状態はありません。帰還には遅延を入れます。過去の試験は整数ポートのコールバックを模擬したものです。Simulink 本体と実機は未確認です。

```matlab
mex simulation/sf_wg_choose.c c99/wordguard.c -output sf_wg_choose
```
