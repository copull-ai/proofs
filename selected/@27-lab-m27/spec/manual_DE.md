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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C58_pellScaleWord   ·   4637   ·   PellReserve.pellScaleWord

C58_pellStepWord   ·   5733   ·   PellReserve.pellStepWord
