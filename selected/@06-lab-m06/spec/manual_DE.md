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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

B56_rise64   ·   4637   ·   PulseTriples.rise64

B56_triple64   ·   5733   ·   PulseTriples.triple64
