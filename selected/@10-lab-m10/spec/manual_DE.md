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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

B55_critical64   ·   4637   ·   ResilientCuts.critical64

B55_permit64   ·   5733   ·   ResilientCuts.permit64
