# Aufrunden im Verhältnis 128 zu 225

Skaliere mit dem Faktor 128 durch 225 und bestimme die kleinste hinreichende ganze Zahl.

## Versuch

Multipliziere das Ergebnis mit 225 und prüfe, ob eins weniger zu klein wäre.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Eingabe 3 ergibt Ziel 384. Das erste ausreichende Vielfache von 225 ist 450, also lautet das Ergebnis 2.

## Voraussetzungen

Eingaben sind nichtnegativ. Referenz sind exakte ganzzahlige Produkte.

## Grenzen

Beliebige Faktoren und reelle Grenzwerte sind ausgenommen.

## Reihenfolge und Breite

R65_cut → lesson_r65_cut(x u64, step u64) → u64

R65_recover → lesson_r65_recover(x u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

R65_cut   ·   4637   ·   SchurClock.cut

R65_recover   ·   69648   ·   SchurClock.recover
