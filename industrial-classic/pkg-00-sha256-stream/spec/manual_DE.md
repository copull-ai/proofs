# SHA-256 für Dateien in Teilstücken

**Umfang der Prüfung.** Der von Hand geschriebene C- und Rust-Code
dient als Referenz für Tests mit arithmetischen Modellen und Testvektoren.
Die Tests setzen Prüfprogramm, Werkzeugkette und Laufzeitumgebung voraus.
Die Lean-Beweise betreffen die Arithmetik im Modell. Die Äquivalenz des
übersetzten C- oder Rust-Codes mit dem Modell, konstante Laufzeit auf
Hardware und das physische Löschen von Speicher sind nicht formal bewiesen.

## Schon beim Empfang prüfen
Alle Abschnitte einer Datei gehen in derselben Reihenfolge in denselben Zustand ein. Den Abschluss führen Sie genau einmal aus. Die Abschnitte a und bc ergeben denselben Wert wie abc in einem Aufruf. Die ersten vier Ausgabebytes lauten ba 78 16 bf. Prüfen Sie alle 32 Bytes anhand eines vertrauenswürdig übermittelten Vergleichswerts. Der Hashwert allein weist den Herausgeber nicht nach.

```c
#include "sha256.h"
int digest_of(const uint8_t *input, size_t n, uint8_t out[32]) {
    sha256_ctx ctx;
    return sha256_init(&ctx) && sha256_update(&ctx, input, n)
        && sha256_final(&ctx, out);
}
```

Für mehrere Abschnitte rufen Sie sha256_update zwischen Initialisierung und Abschluss wiederholt auf. Prüfen Sie jeden Rückgabewert. Null kennzeichnet einen Fehler. Halten Sie Eingabe, Ausgabe und Zustand getrennt. Greifen Sie nie gleichzeitig auf denselben Zustand zu. Initialisieren Sie ihn vor jeder weiteren Nachricht neu.

## Aussage des Beweises
Sei m+n = 64q+r mit 0 ≤ r < 64. Der Satz splitBatch zeigt, dass das Einlesen zweier Abschnitte und die Rechnung über die vollständig aufgefüllte Nachricht in allen acht 32-Bit-Wörtern übereinstimmen. Bei 55 Restbytes reicht ein Abschlussblock, bei 56 braucht man zwei. Geben Sie bei jedem Wort das höchstwertige Byte zuerst aus.
Betrachtet werden ganze Bytes nach der SHA-256-Spezifikation in FIPS 180-4. Die Gesamtlänge muss unter 2 hoch 61 Bytes liegen. Je Aufruf sind höchstens 4.294.967.295 Bytes innerhalb des verfügbaren Adressraums zulässig. Das Lean-Modell behandelt Rotationen, Auswahl, Mehrheitsbildung, modulare Addition und 64 Runden pro Block. Konstanten, Bytereihenfolge und Sprachfassungen wurden gesondert geprüft. Daraus folgt keine Zertifizierung oder Aussage zur kryptografischen Stärke.

## Schnittstellen
C99 setzt Bytes mit acht Bits und unsigned int mit höchstens 32 Bits voraus. Unter C++20 dienen update und finish am Objekt sha2::sha256 zum Einlesen und Abschließen. In Rust erzeugt Sha256::new den Zustand. Auf update folgt finalize, das den Zustand verbraucht. Die Rust-Bibliothek nutzt no_std und verbietet unsicheren Code. Beim Binden können Hilfsroutinen für Grenzen und Speicheroperationen nötig sein.
Jede Wasm-Instanz hat einen Zustand und 196.608 Bytes festen Speicher. Nach sha_init schreiben Sie bis zu 65.536 Bytes an die von sha_input gelieferte Position. Übergeben Sie die Länge an sha_update. Prüfen Sie, ob sha_final eine Position ungleich null liefert. Kopieren Sie die 32 Bytes vor der nächsten Initialisierung.
WGSL arbeitet mit einer Arbeitsgruppe pro Aufruf. Auf die 32-Bit-Anzahl in Bindung 0 folgen die Eingabebytes vom niederwertigsten Byte an. Bindung 1 enthält acht Ergebniswörter. main erwartet die Bytezahl und ergänzt das Ende selbst. Bei compress_stream geben Sie die Zahl vollständiger Blöcke zu je 64 Bytes an. Hier übernimmt der Aufrufer Startwerte und Auffüllung einschließlich der Bitlänge in Big-Endian-Reihenfolge.
Nach dem Rücksetzen nehmen RTL und SPS jeweils bei Bereitschaft ein Byte an. Signalisieren Sie den Abschluss in einem eigenen Bereitschaftstakt ohne gültiges Eingabebyte. Fertig- und Fehleranzeige bleiben bis zum Rücksetzen bestehen. Lesen Sie die acht Wörter ab dem höchstwertigen Wort.

## Eigene Prüfung
Führen Sie `./verify.sh` im Paketverzeichnis auf einem POSIX-System mit `cc` und `gcc` aus. Das Skript prüft den Dateibestand und vergleicht 1.661 Eingaben und Aufteilungen mit einer unabhängigen C99-Referenz. Mit `--manifest` können Sie den separat beschafften Hashwert der Dateiliste angeben. Für ASan und UBSan verwenden Sie folgende Befehle.
```sh
build=$(mktemp -d) && \
  cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror src/test.c \
    -o "$build/sha_test" && COPULL_EDITION_ROOT="$(pwd -P)" "$build/sha_test" --sanitize
```
Die frühere AVR8-Simulation in `receipts/observations.json` ergab für 316 Paare unterschiedlicher Daten mit gleicher Länge und Teilungsstelle jeweils gleiche Taktzahlen für das SDK und für den gesamten Testaufruf. Die Laufzeit auf Hardware wurde nicht gemessen. Der SPS-Test benötigt MatIEC und die daraus erzeugten C-Dateien.
Es gilt die [MIT-Lizenz](../../../LICENSES/MIT.txt). Die externen Prüfwerkzeuge sind separat zu beziehen.

## Einbau auf dem ATmega328P

Übersetzen Sie `src/avr8/sha256.c` anstelle von `src/c99/sha256.c` mit der gemeinsamen Headerdatei und avr-libc. Laut `receipts/images.json` belegte der frühere `-Os`-Build 3.248 Byte Flash für das SDK und 3.540 Byte mit Prüfroutine. Die 288 Tabellenbytes belegten kein statisches SRAM. Der Stapelzeiger wich im Versuch um höchstens 511 Byte ab. Reservieren Sie für Ausgabe und Interrupts zusätzlichen Platz. Das Testabbild enthielt keinen Startcode.

```sh
avr-gcc -mmcu=atmega328p -std=c99 -Os -fno-tree-forwprop -Isrc/c99 -c src/avr8/sha256.c
```
