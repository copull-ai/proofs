# Änderungsbegrenzung um einen Zählschritt

**Umfang der Prüfung.** Der von Hand geschriebene C- und Rust-Code
dient als Referenz für Tests mit arithmetischen Modellen und Testvektoren.
Die Tests setzen Prüfprogramm, Werkzeugkette und Laufzeitumgebung voraus.
Die Lean-Beweise betreffen die Arithmetik im Modell. Die Äquivalenz des
übersetzten C- oder Rust-Codes mit dem Modell, konstante Laufzeit auf
Hardware und das physische Löschen von Speicher sind nicht formal bewiesen.

Die Funktion führt einen digitalen Sollwert in ganzen Schritten an ein Ziel heran. Rufen Sie sie einmal pro Aktualisierung auf. Übergeben Sie das Ergebnis beim nächsten Aufruf als ersten Wert.

```c
#include "c99/word.h"

int main(void) {
    uint32_t x = 10;
    x = copull_word(x, 13, 1, 0);  /* 11 */
    x = copull_word(x, 13, 0, 1);  /* 11, Anstieg gesperrt */
    x = copull_word(x,  9, 0, 2);  /* 10 */
    x = copull_word(x,  9, 0, 2);  /*  9 */
    return x != 9u;
}
```

Speichern Sie das Beispiel als `example.c` in einem separaten Arbeitsverzeichnis. Setzen Sie dort `pkg` auf den absoluten Pfad zum entpackten Paket. Führen Sie `cc -std=c99 -I"$pkg/src" example.c "$pkg/src/c99/word.c" -o example` und dann `./example` aus. Bei Erfolg endet das Programm mit dem Rückgabewert 0.

## Eingaben und Grenzen

Die vier Eingaben und das Ergebnis sind vorzeichenlose 32-Bit-Zahlen. Übergeben Sie den bisherigen Wert, das Ziel, die Freigabe für den Anstieg und die Freigabe für das Absenken in dieser Reihenfolge. Null sperrt die jeweilige Richtung. Jeder andere Wert gibt sie frei. Der Betrag der Freigabe ändert die Schrittweite nicht.

- Unterhalb des Ziels steigt der Wert bei Freigabe um eins. Oberhalb sinkt er bei Freigabe um eins. Sonst bleibt er gleich.
- Das Ergebnis liegt zwischen dem bisherigen Wert und dem Ziel. Bei festem Ziel und beiden Freigaben entspricht die Zahl der Aufrufe bis zum ersten Erreichen genau dem Betrag der Differenz. Eine Sperre kann das Erreichen beliebig verzögern.
- Anfangswert und Reihenfolge der Aufrufe kommen von außen. Sind beide Richtungen gesperrt, bleibt der Wert unverändert.
- Für Werte von −2³¹ bis 2³¹−1 addieren Sie vor dem Aufruf 2³¹ und ziehen danach 2³¹ ab. Rechnen Sie dabei vorzeichenbehaftet mit 64 Bit. Die Freigaben bleiben vorzeichenlos. Das reine C99-Referenzorakel (`src/oracle.c`) prüft die ganzzahlige Intervallprojektion direkt.

Die strikten Vergleiche halten das ausgewählte Ergebnis im Bereich. Die Rust-Operationen mit Überlaufsemantik verwenden nur 0 oder 1 als Schritt. In Verilog können verworfene Zwischenwerte an den Grenzen abgeschnitten werden. Der Ausgang bleibt exakt. Die Berechnung benötigt keine Division.

## Schnittstellen

| Form | Aufruf und Anschluss |
| --- | --- |
| C99 | `src/c99/word.h` einbinden, `src/c99/word.c` mitübersetzen und `copull_word` aufrufen. |
| C++20 | `src/cpp20/ramp.hpp` einbinden und `ramp::step` aufrufen. Die optionale Simulink-Datei `rampstep.cpp` verwendet vier skalare uint32-Eingänge. Ausgang über Unit Delay zurückführen. |
| Rust | `src/rust/ramp.rs` als Crate `ramp` bauen und `ramp::step` aufrufen. Die Bibliothek verwendet `no_std` und verbietet unsicheren Code. |
| SPS | `RampStep` aus `src/plc/ramp.st` mit vier UDINT-Werten aufrufen. Ergebnis zwischen den Zyklen speichern. |
| Verilog | `copull_word` aus `src/rtl/word.v` instanziieren. `a,b,c,d` in der angegebenen Reihenfolge anschließen und `y` extern registrieren. |
| Wasm | `openRamp` aus `src/wasm/ramp.mjs` importieren. `const step = await openRamp(bytes)` lädt die mitgelieferten Modulbytes. Der Rückgabewert ist vorzeichenlos. |

## Prüfen

Führen Sie `./verify.sh` im Paketverzeichnis auf einem POSIX-System mit `cc` aus. Das Skript prüft den Dateibestand und vergleicht 85.592 C99-Zeilen mit der ganzzahligen Intervallprojektion aus `src/oracle.c`. Für ASan und UBSan verwenden Sie folgende Befehle.

```sh
build=$(mktemp -d) && \
  cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror src/test.c src/oracle.c \
    -o "$build/ramp_test" && COPULL_EDITION_ROOT="$(pwd -P)" "$build/ramp_test" --sanitize
```

Beim früheren SPS-Test wurde der von MatIEC erzeugte C-Code ausgeführt. Der C99-Baustein erhält an einem Eingang vier Wörter und liefert ein Wort. Die dokumentierten Tests verwendeten simulierte Rückrufe. Simulink, reale Geräte, Taktschwankungen und Anlagenverhalten sind ungeprüft. Die Laufzeit kann von den Eingaben abhängen.
