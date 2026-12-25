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

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B57_received64   ·   4637   ·   PrimeLedger.received64

B57_surpass64   ·   5733   ·   PrimeLedger.surpass64
