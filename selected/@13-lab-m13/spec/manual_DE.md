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

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

S56_fitProduct   ·   4637   ·   PrimeReadout.fitProduct

S56_validQuot   ·   4637   ·   PrimeReadout.validQuot
