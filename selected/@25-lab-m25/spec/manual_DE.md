# Erreichen einer Schwelle speichern

Beobachte den Fehlbetrag und speichere das erste Erreichen der Schwelle einschließlich Gleichheit.

## Versuch

Gib zuerst die Schwelle selbst und dann einen kleineren Wert ein.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Bei Schwelle 7 setzt der Wert 7 das Bit. Eine folgende 6 lässt es gesetzt.

## Voraussetzungen

Starte mit Speicherwert null und übergib ein Trefferbit von 0 oder 1.

## Grenzen

Aus einem Bit lassen sich Zeitpunkt und Anzahl nicht rekonstruieren.

## Reihenfolge und Breite

C65_chainFreeWord → lesson_c65_chainFreeWord(threshold u64, score u64) → u64

C65_chainHitWord → lesson_c65_chainHitWord(threshold u64, score u64) → u64

C65_chainJoinWord → lesson_c65_chainJoinWord(seen u64, hit u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

C65_chainFreeWord   ·   4637   ·   ChainTable.chainFreeWord

C65_chainHitWord   ·   4637   ·   ChainTable.chainHitWord

C65_chainJoinWord   ·   4637   ·   ChainTable.chainJoinWord
