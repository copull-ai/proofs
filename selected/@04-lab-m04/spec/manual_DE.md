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

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B51_aim64   ·   5733   ·   PulseWindow.aim64

B51_bit64   ·   4637   ·   PulseWindow.bit64

B51_emit64   ·   5733   ·   PulseWindow.emit64
