# Strikte Schranke für Zuwächse

Melde nur einen positiven Zuwachs oberhalb der Grenze.

## Versuch

Prüfe knapp unter, genau auf und knapp über der Schwelle.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Von 3 bis 8 ist der Zuwachs gleich der Grenze 5. Erst bei 9 folgt die Meldung.

## Voraussetzungen

Verwende nichtnegative Endpunkte auf derselben Skala.

## Grenzen

Überläufe und Zwischenstände werden nicht erfasst.

## Reihenfolge und Breite

B57_received64 → lesson_b57_received64(initial u64, final u64) → u64

B57_surpass64 → lesson_b57_surpass64(initial u64, final u64, limit u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

B57_received64   ·   4637   ·   PrimeLedger.received64

B57_surpass64   ·   5733   ·   PrimeLedger.surpass64
