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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

R70_changes   ·   4637   ·   Erdos_231.Cube.changes

R70_gap   ·   4637   ·   Erdos_231.Cube.gap

R70_ready   ·   69648   ·   Erdos_231.Cube.ready

R70_spend   ·   4637   ·   Erdos_231.Cube.spend
