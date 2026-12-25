# Ein Abschnitt, eine Buchung

Ein gespeichertes Besuchsbit verhindert eine zweite Buchung. Belegung und Spielraum werden getrennt geprüft.

## Versuch

Durchlaufe den Abschnitt zweimal und übernimm das erste Besuchsbit.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Ein Abschnitt der Länge 12 trägt erst 12 und dann 0 bei.

## Voraussetzungen

Ein von null verschiedener Wert gilt als wahr. Nur der erste Besuch liefert die Länge.

## Grenzen

Der Aufrufer legt das Rücksetzen der Markierung fest.

## Reihenfolge und Breite

B53_fits64 → lesson_b53_fits64(source u64, sink u64, amount u64) → u64

B53_insert64 → lesson_b53_insert64(identical u64, edge u64, shared u64) → u64

B53_level64 → lesson_b53_level64(exchange u64, left u64, right u64) → u64

B54_cost64 → lesson_b54_cost64(seen u64, length u64) → u64

B54_flag64 → lesson_b54_flag64(at_meter u64, prior u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B53_fits64   ·   5733   ·   TwinLink.fits64

B53_insert64   ·   5733   ·   TwinLink.insert64

B53_level64   ·   5733   ·   TwinLink.level64

B54_cost64   ·   4637   ·   SingleMeter.cost64

B54_flag64   ·   4637   ·   SingleMeter.flag64
