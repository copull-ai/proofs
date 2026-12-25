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

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

C59_wilsonAdvanceWord   ·   69648   ·   WilsonWords.wilsonAdvanceWord

C59_wilsonCursorWord   ·   4637   ·   WilsonWords.wilsonCursorWord

C60_rootSpanWord   ·   4637   ·   WilsonWords.rootSpanWord
