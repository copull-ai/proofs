# Bereichstest ohne Quadratwurzel

Prüfe, ob das nächste Quadrat eine Grenze überschreitet, auch wenn es nicht in ein Wort passt.

## Versuch

Halte den Radius beim Überschreiten einer Quadratzahl fest.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Auf Kandidat 3 folgt Quadrat 16. Der Test gelingt bei 15 und scheitert bei 16.

## Voraussetzungen

Die Grenze ist größer als eins, der Kandidat kleiner als die Grenze.

## Grenzen

Die untere Quadratschätzung ist separat nötig. Diese Prüfung allein legt die ganzzahlige Wurzel nicht fest.

## Reihenfolge und Breite

C59_wilsonAdvanceWord → lesson_c59_wilsonAdvanceWord(carry u64) → u64

C59_wilsonCursorWord → lesson_c59_wilsonCursorWord(bound u64, cursor u64) → u64

C60_rootSpanWord → lesson_c60_rootSpanWord(bound u64, radius u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C59_wilsonAdvanceWord   ·   69648   ·   WilsonWords.wilsonAdvanceWord

C59_wilsonCursorWord   ·   4637   ·   WilsonWords.wilsonCursorWord

C60_rootSpanWord   ·   4637   ·   WilsonWords.rootSpanWord
