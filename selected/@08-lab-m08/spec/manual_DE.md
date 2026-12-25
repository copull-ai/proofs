# Rückweg einer Wortsummation

Beobachte den Übertrag getrennt und rekonstruiere einen Summanden aus Ergebnis und zwei bekannten Eingaben.

## Versuch

Addiere 1 zum größten Wort und bestimme den zweiten Summanden.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Größtes Wort plus 1 ergibt 0 mit Übertrag 1.

## Voraussetzungen

Addition und Umkehr arbeiten modulo 2 hoch 64.

## Grenzen

Das Übertragsbit betrifft nur die ersten beiden Summanden.

## Reihenfolge und Breite

B58_payload64 → lesson_b58_payload64(x u64, y u64, carry u64) → u64

B58_spill64 → lesson_b58_spill64(x u64, y u64) → u64

B59_payload64 → lesson_b59_payload64(x u64, y u64, carry u64) → u64

B59_reverse64 → lesson_b59_reverse64(value u64, x u64, carry u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B58_payload64   ·   5733   ·   PowerRegisters.payload64

B58_spill64   ·   4637   ·   PowerRegisters.spill64

B59_payload64   ·   5733   ·   PowerRegisters.payload64

B59_reverse64   ·   5733   ·   PowerRegisters.reverse64
