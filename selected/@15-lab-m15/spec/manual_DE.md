# Übertrag vor der Addition

Vergleiche den verbleibenden Spielraum vor der Addition mit dem zweiten Wort.

## Versuch

Setze ein Wort auf den Höchstwert und wechsle beim anderen von 0 auf 1.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Beim größten Wort setzt die Addition von 0 keine Marke. Bei 1 ist sie gesetzt.

## Voraussetzungen

Beide Eingaben sind vorzeichenlose 64-Bit-Zahlen.

## Grenzen

Vorzeichenbehafteter Überlauf und mehrstufige Überträge sind ausgenommen.

## Reihenfolge und Breite

R72_addAlarm → lesson_r72_addAlarm(x u64, y u64) → u64

R72_nonzero → lesson_r72_nonzero(value u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

R72_addAlarm   ·   4637   ·   Crystal.IntegerComplexity.Channels.addAlarm

R72_nonzero   ·   69648   ·   Crystal.IntegerComplexity.Channels.nonzero
