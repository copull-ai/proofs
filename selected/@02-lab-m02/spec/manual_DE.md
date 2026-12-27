# Ein Schritt unter der Obergrenze

Begrenze einen Wert und prüfe, ob er nach einem Schritt noch echt unter der Grenze liegt.

## Versuch

Halte die Obergrenze fest und prüfe die letzten beiden Werte darunter.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Bei Grenze 9 ist 7 zulässig und 8 gesperrt.

## Voraussetzungen

Es gelten nichtnegative ganze Zahlen und eine strikte obere Schranke.

## Grenzen

Das Erreichen der Grenze erfüllt den Test nicht.

## Reihenfolge und Breite

R71_clamp → lesson_r71_clamp(value u64, limit u64) → u64

R71_direct → lesson_r71_direct(n u64, ceiling u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

R71_clamp   ·   4637   ·   Erdos493.Layout.clamp

R71_direct   ·   4637   ·   Erdos493.Layout.direct
