# Positiver Radius und Kontaktcode

Prüfe positive Gleichheit und trenne den entarteten Fall mit Radius null.

## Versuch

Vergleiche den Test für zwei Nullradien und zwei Einheitsradien.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Das Paar 0, 0 scheitert. Das Paar 1, 1 besteht. Code 2 ist kein Kontakt.

## Voraussetzungen

Gleiche Radien müssen positiv sein. Nur Code 1 bedeutet Kontakt.

## Grenzen

Die geometrische Herleitung des Kontaktcodes gehört nicht zur Übung.

## Reihenfolge und Breite

S59_area → lesson_s59_area(a u64, b u64) → u64

S59_contact → lesson_s59_contact(code u64) → u64

S59_radius → lesson_s59_radius(s u64, z u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

S59_area   ·   4637   ·   ShellMeter.area

S59_contact   ·   69648   ·   ShellMeter.contact

S59_radius   ·   4637   ·   ShellMeter.radius
