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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

S57_group   ·   69648   ·   PhaseWitness.group

S57_label   ·   69648   ·   PhaseWitness.label

S57_lift   ·   4637   ·   PhaseWitness.lift
