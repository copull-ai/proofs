# Aufrunden im Verhältnis 128 zu 225

Skaliere mit dem Faktor 128 durch 225 und bestimme die kleinste hinreichende ganze Zahl.

## Versuch

Multipliziere das Ergebnis mit 225 und prüfe, ob eins weniger zu klein wäre.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Eingabe 3 ergibt Ziel 384. Das erste ausreichende Vielfache von 225 ist 450, also lautet das Ergebnis 2.

## Voraussetzungen

Eingaben sind nichtnegativ. Referenz sind exakte ganzzahlige Produkte.

## Grenzen

Beliebige Faktoren und reelle Grenzwerte sind ausgenommen.

## Reihenfolge und Breite

R65_cut → lesson_r65_cut(x u64, step u64) → u64

R65_recover → lesson_r65_recover(x u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

R65_cut   ·   4637   ·   SchurClock.cut

R65_recover   ·   69648   ·   SchurClock.recover
