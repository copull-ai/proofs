# Dreiergruppen mit Markierungsbit

Teile neun Positionen in Dreiergruppen und markiere ausgewählte Stellen im niederwertigsten Bit.

## Versuch

Lies Gruppe und Markierung getrennt aus.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Position 5 liegt in Gruppe 1. Ihr Wert ist zweimal 1 plus 1, also 3.

## Voraussetzungen

Positionen 0 bis 8 sind vorgesehen. Die Marke steht an 0, 5 und 8.

## Grenzen

Größere Werte landen ebenfalls in der letzten Gruppe. Prüfe den Bereich separat.

## Reihenfolge und Breite

S57_group → lesson_s57_group(index u64) → u64

S57_label → lesson_s57_label(index u64) → u64

S57_lift → lesson_s57_lift(s u64, r u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

S57_group   ·   69648   ·   PhaseWitness.group

S57_label   ·   69648   ·   PhaseWitness.label

S57_lift   ·   4637   ·   PhaseWitness.lift
