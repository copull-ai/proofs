# Steigende Flanke mit zwei Sperren

Erkenne den Übergang von null auf ungleich null und lasse ihn bei zwei inaktiven Sperren durch.

## Versuch

Schalte jede Sperre einzeln und vergleiche Erkennung und Freigabe.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Der Übergang von 0 auf 7 ist eine Flanke. Jede einzelne Sperre hebt die Freigabe auf.

## Voraussetzungen

Übergib zwei aufeinanderfolgende Werte in zeitlicher Reihenfolge.

## Grenzen

Kurze Impulse zwischen Proben und asynchrone Signale sind ausgenommen.

## Reihenfolge und Breite

B55_critical64 → lesson_b55_critical64(before u64, after u64) → u64

B55_permit64 → lesson_b55_permit64(edge u64, shut_a u64, shut_b u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B55_critical64   ·   4637   ·   ResilientCuts.critical64

B55_permit64   ·   5733   ·   ResilientCuts.permit64
