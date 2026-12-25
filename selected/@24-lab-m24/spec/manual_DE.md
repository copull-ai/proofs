# Zwei aufeinanderfolgende Intervalle

Ordne einen Zeitpunkt zwei halboffenen Abschnitten oder dem Rest zu, ohne die Längen im Wort zu addieren.

## Versuch

Setze die Zeit nacheinander auf die beiden rechten Endpunkte.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Bei Längen 3 und 5 liegt Zeitpunkt 3 im zweiten Abschnitt und 8 hinter beiden.

## Voraussetzungen

Die Längen sind nichtnegativ, die Zeit beginnt bei null.

## Grenzen

Ein Abschnitt der Länge null enthält keinen Zeitpunkt.

## Reihenfolge und Breite

B49_order64 → lesson_b49_order64(first u64, second u64, t u64) → u64

B49_requested64 → lesson_b49_requested64(first u64, second u64, slot u64) → u64

B50_count64 → lesson_b50_count64(endpoint u64, count u64) → u64

B50_mirror64 → lesson_b50_mirror64(endpoint u64, position u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B49_order64   ·   5733   ·   Frobenius.Transfer.order64

B49_requested64   ·   5733   ·   Frobenius.Transfer.requested64

B50_count64   ·   4637   ·   Frobenius.Transfer.Gaps.count64

B50_mirror64   ·   4637   ·   Frobenius.Transfer.Gaps.mirror64
