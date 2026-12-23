# Level 2 S-function / Simulationsblock / シミュレーションブロック

    sf_wg_choose   uint32[4] -> uint32[1]

Run in the source folder with a supported C99 MEX toolchain. Starting point for an integrator. Only the integer port contract was checked with a local callback harness. No vendor simulator, code generator, hardware or plant was run. One direct feedthrough sample per call, inherited sample time, no hidden state. Supply valid state and reset explicitly. Add a discrete delay on any feedback. The block is for offline simulation only. Use two consecutive uint32 signals, low word then high, for each signed 64-bit entry where indicated.

Im Quellordner mit einer geeigneten C99-MEX-Werkzeugkette ausführen. Die Übergabe der Ganzzahlfelder wurde lokal mit nachgebildeten Rückrufen geprüft. Die Simulation im Zielsystem steht aus. Direkter Durchgriff, geerbte Abtastzeit. Zustand und Rücksetzung von außen zuführen und jede Rückführung um einen Takt verzögern. Nur zur Offline-Simulation. Bei vorzeichenbehafteten 64-Bit-Werten kommt das niederwertige 32-Bit-Wort zuerst.

src 内で C99 対応の MEX を使うための例。整数ポートの受渡しを模擬呼出しで検査。製品版シミュレータと実機は未実行。周期は継承し、状態とリセットを入力に与える。直達なので帰還には必ず離散遅延を置く。オフラインのシミュレーション用。符号付き64ビット値の欄は下位語、上位語の順で2語を使う。

```matlab
mex simulation/sf_wg_choose.c c99/wordguard.c -output sf_wg_choose
```
