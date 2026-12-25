# Transferrichtung umkehren

Vertausche die beiden Mengen und prüfe übertragbare Menge und Ordnungsbit.

## Versuch

Nutze die Funktionen aus Blatt 4 und kehre Reihenfolge und Richtung um.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Die Paare 2, 8 mit Richtung 0 und 8, 2 mit Richtung 1 liefern beide 6.

## Voraussetzungen

Richtung null verwendet die positive Differenz von rechts nach links. Sonst gilt die Gegenrichtung.

## Grenzen

Bei Gleichstand sind beide Abstände null. Dann kann das Ordnungsbit nicht einfach negiert werden.

## Reihenfolge und Breite

B51_aim64 → lesson_b51_aim64(a u64, b u64, direction u64) → u64

B51_bit64 → lesson_b51_bit64(a u64, b u64) → u64

B51_emit64 → lesson_b51_emit64(a u64, b u64, step u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B51_aim64   ·   5733   ·   PulseWindow.aim64

B51_bit64   ·   4637   ·   PulseWindow.bit64

B51_emit64   ·   5733   ·   PulseWindow.emit64
