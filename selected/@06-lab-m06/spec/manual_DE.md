# Positive Zuwächse und drei Beobachtungen

Setze Rückgänge auf null und prüfe drei gleichzeitig positive Beobachtungen.

## Versuch

Bilde drei aufeinanderfolgende Zuwächse und setze den mittleren auf null.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Aus 3, 6, 6, 8 folgen die Zuwächse 3, 0, 2. Der gemeinsame Test schlägt fehl.

## Voraussetzungen

Vergleiche vor der Subtraktion. Beobachtungen sind nichtnegativ.

## Grenzen

Die Folge und die Höhe eines Rückgangs sind so nicht rekonstruierbar.

## Reihenfolge und Breite

B56_rise64 → lesson_b56_rise64(before u64, after u64) → u64

B56_triple64 → lesson_b56_triple64(a u64, b u64, c u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B56_rise64   ·   4637   ·   PulseTriples.rise64

B56_triple64   ·   5733   ·   PulseTriples.triple64
