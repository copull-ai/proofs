# Umschalten und Reststrecke

Erkenne einen Positionswechsel und verbrauche genau den Abstand zum Ziel.

## Versuch

Vertausche die Endpunkte und vergleiche Abstand und Endstand.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Von 9 nach 4 beträgt die Strecke 5. Nach Abzug von 5 steht der Wert auf 4.

## Voraussetzungen

Positionen sind vorzeichenlose 64-Bit-Wörter. Ein eigenes Bit prüft, ob die Verdopplung hineinpasst.

## Grenzen

Über Zeitbedarf oder Geschwindigkeit wird nichts ausgesagt.

## Reihenfolge und Breite

R70_changes → lesson_r70_changes(before u64, after u64) → u64

R70_gap → lesson_r70_gap(x u64, y u64) → u64

R70_ready → lesson_r70_ready(position u64) → u64

R70_spend → lesson_r70_spend(x u64, y u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

R70_changes   ·   4637   ·   Erdos231.Cube.changes

R70_gap   ·   4637   ·   Erdos231.Cube.gap

R70_ready   ·   69648   ·   Erdos231.Cube.ready

R70_spend   ·   4637   ·   Erdos231.Cube.spend
