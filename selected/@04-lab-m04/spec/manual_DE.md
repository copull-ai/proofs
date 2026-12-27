# Transfer und Reihenfolge

Prüfe die Reihenfolge zweier Mengen nach einem Transfer von der größeren zur kleineren.

## Versuch

Erhöhe die Anforderung schrittweise und beobachte den Gleichstand.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Aus 2 und 8 werden durch Übertrag von 3 zweimal 5. Der strikte Vergleich ist falsch.

## Voraussetzungen

Übertrage die volle Menge nur, wenn sie höchstens dem Abstand entspricht.

## Grenzen

Eine zu große Anforderung lässt beide Mengen unverändert.

## Reihenfolge und Breite

B51_aim64 → lesson_b51_aim64(a u64, b u64, direction u64) → u64

B51_bit64 → lesson_b51_bit64(a u64, b u64) → u64

B51_emit64 → lesson_b51_emit64(a u64, b u64, step u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

B51_aim64   ·   5733   ·   PulseWindow.aim64

B51_bit64   ·   4637   ·   PulseWindow.bit64

B51_emit64   ·   5733   ·   PulseWindow.emit64
