# Einen Schritt im oberen Wort prüfen

Vergleiche einen Kandidaten für die obere Hälfte mit einem in zwei 32-Bit-Hälften aufgeteilten Wort.

## Versuch

Halte die obere Hälfte fest und vergleiche die Entscheidung an beiden Enden der unteren Hälfte.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Bei oberer Hälfte 3 wird der Schritt von 2 um 1 angenommen. Ein Schritt um 2 belässt den Wert bei 2.

## Voraussetzungen

Die Deutung als obere Hälfte setzt eine in 32 Bit darstellbare Kandidatensumme voraus.

## Grenzen

Der Aufrufer bestimmt die Reihenfolge der Kandidatenschritte.

## Reihenfolge und Breite

C58_pellScaleWord → lesson_c58_pellScaleWord(x u64, factor u64) → u64

C58_pellStepWord → lesson_c58_pellStepWord(x u64, prior u64, increment u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

C58_pellScaleWord   ·   4637   ·   PellReserve.pellScaleWord

C58_pellStepWord   ·   5733   ·   PellReserve.pellStepWord
