# Level 2 S-function / Simulationsblock / シミュレーションブロック

    sf_copull_word   uint32[4] -> uint32[1]

In `src`, use a C99 MEX toolchain for offline simulation. The four input words are the previous code, target, rise permission and fall permission. The output is the next code.
The block uses direct feedthrough, inherits the sample time and has no internal state. Add a delay on feedback. Earlier tests used simulated integer callbacks. Simulink and hardware remain untested.

Verwenden Sie in `src` eine C99-MEX-Werkzeugkette für die Offline-Simulation. Die vier Eingabewörter sind Vorwert, Ziel, Anstiegs- und Abfallfreigabe. Der Ausgang liefert den nächsten Wert.
Der Baustein hat direkten Durchgriff, erbt die Abtastzeit und hat keinen internen Zustand. Rückführungen benötigen eine Verzögerung. Frühere Tests verwendeten simulierte Rückrufe für Ganzzahlen. Simulink und Hardware sind ungeprüft.

`src` で C99 対応の MEX を使い、オフラインで模擬します。入力は前回値、目標値、上昇許可、下降許可の順に 4 語、出力は次回値 1 語です。
直達で動作し、周期は継承します。内部状態はありません。帰還には遅延を入れます。過去の試験は整数ポートのコールバックを模擬したものです。Simulink 本体と実機は未確認です。

```matlab
mex simulation/sf_copull_word.c c99/word.c -output sf_copull_word
```
