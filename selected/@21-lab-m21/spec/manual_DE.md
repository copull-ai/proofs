# Quadratische Schranken einer Gitterzelle

Begrenze eine monotone quadratische Form auf einer Zelle durch Auswertung zweier Ecken mit Sättigung.

## Versuch

Wähle die untere Ecke und erhöhe für die gegenüberliegende Ecke jede Koordinate um eins.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Der Ursprung liefert 0. Die gegenüberliegende Ecke liefert 28 plus 10 plus 10, also 48.

## Voraussetzungen

Die Koordinaten sind nichtnegativ. Die Gewichte sind 28, 10 und 10, die Grenze ist 33501.

## Grenzen

Daraus folgt kein Einschluss der kontinuierlichen Lorenz-Bahn.

## Reihenfolge und Breite

L20_sample16 → lesson_l20_sample16(x u16, y u16, z u16) → u16

L20_upperSample16 → lesson_l20_upperSample16(x u16, y u16, z u16) → u16

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

L20_sample16   ·   5551   ·   Lorenz.Sensor.sample16

L20_upperSample16   ·   5551   ·   Lorenz.Sensor.upperSample16
