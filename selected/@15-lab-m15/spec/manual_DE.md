# Übertrag vor der Addition

Vergleiche den verbleibenden Spielraum vor der Addition mit dem zweiten Wort.

## Versuch

Setze ein Wort auf den Höchstwert und wechsle beim anderen von 0 auf 1.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Beim größten Wort setzt die Addition von 0 keine Marke. Bei 1 ist sie gesetzt.

## Voraussetzungen

Beide Eingaben sind vorzeichenlose 64-Bit-Zahlen.

## Grenzen

Vorzeichenbehafteter Überlauf und mehrstufige Überträge sind ausgenommen.

## Reihenfolge und Breite

R72_addAlarm → lesson_r72_addAlarm(x u64, y u64) → u64

R72_nonzero → lesson_r72_nonzero(value u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

R72_addAlarm   ·   4637   ·   Crystal.IntegerComplexity.Channels.addAlarm

R72_nonzero   ·   69648   ·   Crystal.IntegerComplexity.Channels.nonzero
