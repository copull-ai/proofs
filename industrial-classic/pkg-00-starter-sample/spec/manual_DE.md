# Änderungsbegrenzung um einen Zählschritt

Die Funktion führt einen digitalen Sollwert in ganzen Schritten an ein Ziel heran. Rufen Sie sie einmal pro Aktualisierung auf. Übergeben Sie das Ergebnis beim nächsten Aufruf als ersten Wert.

```c
#include "c99/word.h"

int main(void) {
    uint32_t x = 10;
    x = trism_word(x, 13, 1, 0);  /* 11 */
    x = trism_word(x, 13, 0, 1);  /* 11, Anstieg gesperrt */
    x = trism_word(x,  9, 0, 2);  /* 10 */
    x = trism_word(x,  9, 0, 2);  /*  9 */
    return x != 9u;
}
```

Speichern Sie das Beispiel als `example.c` in einem separaten Arbeitsverzeichnis. Setzen Sie dort `pkg` auf den absoluten Pfad zum entpackten Paket. Führen Sie `cc -std=c99 -I"$pkg/src" example.c "$pkg/src/c99/word.c" -o example` und dann `./example` aus. Bei Erfolg endet das Programm mit dem Rückgabewert 0.

## Eingaben und Grenzen

Die vier Eingaben und das Ergebnis sind vorzeichenlose 32-Bit-Zahlen. Übergeben Sie den bisherigen Wert, das Ziel, die Freigabe für den Anstieg und die Freigabe für das Absenken in dieser Reihenfolge. Null sperrt die jeweilige Richtung. Jeder andere Wert gibt sie frei. Der Betrag der Freigabe ändert die Schrittweite nicht.

- Unterhalb des Ziels steigt der Wert bei Freigabe um eins. Oberhalb sinkt er bei Freigabe um eins. Sonst bleibt er gleich.
- Das Ergebnis liegt zwischen dem bisherigen Wert und dem Ziel. Bei festem Ziel und beiden Freigaben entspricht die Zahl der Aufrufe bis zum ersten Erreichen genau dem Betrag der Differenz. Eine Sperre kann das Erreichen beliebig verzögern.
- Anfangswert und Takt kommen von außen. Die Funktion speichert intern keinen Zustand. Bei zwei Sperren bleibt der bisherige Wert ablesbar. Alle 2³² Zustände sind unterscheidbar. Es gibt keine reservierten Werte. Die Vorgeschichte ist im Allgemeinen nicht rekonstruierbar.
- Für Werte von −2³¹ bis 2³¹−1 addieren Sie vor dem Aufruf 2³¹ und ziehen danach 2³¹ ab. Rechnen Sie dabei vorzeichenbehaftet mit 64 Bit. Die Freigaben bleiben vorzeichenlos. Die Python-Referenz bietet `encode`, `decode` und `signed_step`.

Die strikten Vergleiche halten das ausgewählte Ergebnis im Bereich. Die Rust-Operationen mit Überlaufsemantik verwenden nur 0 oder 1 als Schritt. In Verilog können verworfene Zwischenwerte an den Grenzen abgeschnitten werden. Der Ausgang bleibt exakt. Die Berechnung benötigt keine Division.

## Schnittstellen

| Form | Aufruf und Anschluss |
| --- | --- |
| C99 | `src/c99/word.h` einbinden, `src/c99/word.c` mitübersetzen und `trism_word` aufrufen. |
| C++20 | `src/cpp20/ramp.hpp` einbinden und `ramp::step` aufrufen. Die optionale Simulink-Datei `rampstep.cpp` verwendet vier skalare uint32-Eingänge. Ausgang über Unit Delay zurückführen. |
| Rust | `src/rust/ramp.rs` als Crate `ramp` bauen und `ramp::step` aufrufen. Die Bibliothek verwendet `no_std` und verbietet unsicheren Code. |
| SPS | `RampStep` aus `src/plc/ramp.st` mit vier UDINT-Werten aufrufen. Ergebnis zwischen den Zyklen speichern. |
| Verilog | `trism_word` aus `src/rtl/word.v` instanziieren. `a,b,c,d` in der angegebenen Reihenfolge anschließen und `y` extern registrieren. |
| Wasm | `openRamp` aus `src/wasm/ramp.mjs` importieren. `const step = await openRamp(bytes)` lädt die mitgelieferten Modulbytes. Der Rückgabewert ist vorzeichenlos. |

## Prüfen

Führen Sie im Paketverzeichnis `./verify.sh` aus, um den Dateibestand und das Standardbeispiel zu prüfen. Lassen Sie das Paket unverändert. Starten Sie im Paketverzeichnis `python3 -ISB src/test.py` mit Python ab 3.11 und einem C99-Compiler. Der Standardlauf vergleicht 85.592 Fälle mit einer ganzzahligen Intervallprojektion. Für alle sechs Formen verwenden Sie `python3 -ISB src/test.py --all --iec-include "$MATIEC_C"`. Setzen Sie `MATIEC_C` auf das C-Headerverzeichnis von MatIEC. Benötigt werden C++20, Rust mit Host-Standardbibliothek für das Prüfprogramm, MatIEC, Icarus Verilog und Node.js im Suchpfad.

Die Prüfungen betreffen Quellverhalten, Übersetzungen und ausgewiesene Modelle. Der Simulink-Betrieb, reale Geräte, Taktschwankungen und das Verhalten einer Anlage sind ungeprüft. Verzweigungen können von Eingaben abhängen. Eine feste Laufzeit ist nicht garantiert.
