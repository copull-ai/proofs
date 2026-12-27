# Schranke für einen 16-Bit-Quotienten

Prüfe die Breite eines Quotienten durch Produktvergleich, ohne ihn zu berechnen.

## Versuch

Prüfe das 65536-Fache des Divisors und seine Nachbarn.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Für Divisor 3 ist 196607 zulässig, 196608 wird abgewiesen.

## Voraussetzungen

Der Divisor liegt zwischen 1 und 2 hoch 32. Die Summe ist nichtnegativ.

## Grenzen

Null und zu große Divisoren werden abgewiesen. Das separate Produkt liefert nur das untere Wort.

## Reihenfolge und Breite

S56_fitProduct → lesson_s56_fitProduct(factor u64, digit u64) → u64

S56_validQuot → lesson_s56_validQuot(total u64, divisor u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

S56_fitProduct   ·   4637   ·   PrimeReadout.fitProduct

S56_validQuot   ·   4637   ·   PrimeReadout.validQuot
