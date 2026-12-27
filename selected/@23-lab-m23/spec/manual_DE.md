# Quadratische Schalen abzählen

Zähle die neuen Gitterpunkte eines vergrößerten Quadrats und bestimme eine Zeilenposition.

## Versuch

Bilde die Differenz zweier aufeinanderfolgender Quadratzahlen und vergleiche die Schalengröße.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Von Seitenlänge 3 auf 4 kommen 16 weniger 9, also 7 Punkte hinzu.

## Voraussetzungen

Der Radius ist nichtnegativ. Zeilenpositionen beginnen bei 1.

## Grenzen

Bei mehr als 64 Bit steht nur das untere Wort zur Verfügung.

## Reihenfolge und Breite

C62_areaRowWord → lesson_c62_areaRowWord(r u64, m u64) → u64

C62_areaTipWord → lesson_c62_areaTipWord(radius u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C62_areaRowWord   ·   4637   ·   TwoSquareEngine.areaRowWord

C62_areaTipWord   ·   69648   ·   TwoSquareEngine.areaTipWord
