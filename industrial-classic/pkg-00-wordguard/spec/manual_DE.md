# WordGuard · Vergleich, Auswahl und Löschen von 32-Bit-Wörtern

**Umfang der Prüfung.** Der von Hand geschriebene C- und Rust-Code
dient als Referenz für Tests mit arithmetischen Modellen und Testvektoren.
Die Tests setzen Prüfprogramm, Werkzeugkette und Laufzeitumgebung voraus.
Die Lean-Beweise betreffen die Arithmetik im Modell. Die Äquivalenz des
übersetzten C- oder Rust-Codes mit dem Modell, konstante Laufzeit auf
Hardware und das physische Löschen von Speicher sind nicht formal bewiesen.

**Erster Test.** Beschaffen Sie den SHA-256-Wert der Manifestdatei auf einem getrennten, vertrauenswürdigen Weg. Die folgenden Befehle benötigen lediglich einen ISO-C99-Compiler (kein Python erforderlich). Der dritte Befehl nutzt zusätzlich ASan und UBSan. Starten Sie im Paketverzeichnis und verwenden Sie ausschließlich synthetische Testdaten.

```sh
./verify.sh --inventory
./verify.sh
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror src/test.c -o /tmp/wg_test && /tmp/wg_test --sanitize
```

Der erste Befehl prüft die Dateien. Der zweite prüft alle Prüfsummen und die 6.561 C99-Fälle (65.610 Präfixläufe und 32.805 Löschläufe). Der dritte prüft die C99-Fassung mit Sanitizern. Mit `--manifest` legen Sie den erwarteten SHA-256-Wert der Manifestdatei fest.

## Schnittstelle

Die Eingaben a, b, x und y sind vorzeichenlose 32-Bit-Wörter. Stimmen a und b überein, sind alle Maskenbits gesetzt und das Ergebnis ist x. Andernfalls ist die Maske null und das Ergebnis y. Aus 7, 7, 21, 9 folgt 21. Aus 7, 6, 21, 9 folgt 9. Sind x und y gleich, lässt sich die Übereinstimmung aus dem Ergebnis allein nicht ablesen.

Die öffentliche Länge n bezeichnet die Anzahl der 32-Bit-Wörter. Der Vergleich beginnt mit x. Bei vollständiger Übereinstimmung der ersten n Paare wird x gewählt, auch bei leerer Folge. Nach einer Abweichung bleibt y gewählt. Die Spezifikation erfasst den gesamten Bereich.

```c
#include "wordguard.h"
uint32_t demo(void) {
    uint32_t a[2] = {7u, 2u};
    const uint32_t b[2] = {7u, 3u};
    const uint32_t v = wg_scan(21u, 9u, a, b, 2u);
    wg_wipe(a, 2u);
    return v;
}
```

Das Ergebnis ist 9. Die Löschfunktion schreibt null in beide Wörter von `a`. Die reine Funktion `wg_erase_word` liefert null und lässt den Speicher des Aufrufers unverändert. Bei positivem n müssen ausgerichtete, gültige Zeiger auf n zusammenhängende lesbare bzw. beschreibbare Wörter vorliegen. Bei einer Länge von null erlauben C99 und C++20 hier Nullzeiger. Die Lesebereiche dürfen sich überlappen. Verhindern Sie gleichzeitige Änderungen.

## Grenzen der Ausführungen

| Fassung | Prüfung beim Einbau |
|---|---|
| C99 und C++20 | Die Löschfunktion verwendet volatile Schreibzugriffe. Der optionale Simulationsbaustein besitzt vier skalare Eingänge und drei Ausgänge. Übersetzen Sie ihn mit den Headern des Zielsystems. |
| Safe Rust | Bei ungleichen Längen liefert scan den Wert None. Unbeobachtbare gewöhnliche Schreibzugriffe können entfallen. Für Ziele mit 32-Bit-Atomoperationen erwartet wipe_atomic Einträge vom Typ AtomicU32. Die einzelnen Zugriffe erfolgen mit Relaxed. Sie bieten weder eine atomare Gesamtoperation noch eine Synchronisation zwischen Threads. |
| Verilog und PLC ST | In Verilog setzt clear den Folgewert auf null. In der SPS wirkt ClearEn bei aktiviertem Aufruf. Registerfreigabe, Takt und Zuordnung der physischen Ein- und Ausgänge liegen beim Anwender. |
| WebAssembly | Die Schnittstelle prüft Ganzzahlbereiche und Längen. Sie schreibt nur in den gewählten Bereich des linearen Speichers. |

## Prüfnachweise

`proof/scope.json` beschreibt die Wertaussagen. `receipts/checks.json` weist Messungen aus. Wertgleichheit, gleicher Befehlspfad im gebundenen Programm und gleiche physische Dauer sind gesondert nachzuweisen. Ein beobachtetes ΔC von null gilt nur für das angegebene Programm, die Zählweise, die öffentliche Länge und die Messbedingungen. Andere Adressen, Unterbrechungen, Zwischenspeicher, Leistungsaufnahme und Übersetzerversionen liegen außerhalb dieser Aussage.

Prüfen Sie Löschbereich, Erhalt der Schreibzugriffe und Abschlusszeit einzeln. Register, Kopien, Protokolle, Caches und Sicherungsmedien sind ausgenommen. Prüfen Sie vor der Integration das endgültig gebundene Programm, tatsächliche Schreibzugriffe, maximale Stapelbelegung und das Zeitbudget für Unterbrechungen erneut. Die Nutzungsbedingungen stehen in `spec/LICENSE.txt`.
