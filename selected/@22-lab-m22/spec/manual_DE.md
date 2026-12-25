# Bitkomplement und ternäres Inverses

Vergleiche das Bitkomplement mit dem additiven Inversen auf drei Symbolen.

## Versuch

Prüfe zuerst die Zugehörigkeit zum ternären Alphabet und invertiere dann zweimal.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Die Inversion vertauscht 1 und 2 und lässt 0 fest. Das Bitkomplement macht aus 0 eine 1.

## Voraussetzungen

Komplemente gelten für 0 und 1. Die Inversion gilt für die Reste 0 bis 2.

## Grenzen

Außerhalb des jeweiligen Alphabets wird keine Involution behauptet.

## Reihenfolge und Breite

S61_flip → lesson_s61_flip(bit u64) → u64

S61_same → lesson_s61_same(left u64, right u64) → u64

S61_sum → lesson_s61_sum(left u64, right u64) → u64

S62_equal → lesson_s62_equal(a u64, b u64) → u64

S62_opp → lesson_s62_opp(x u64) → u64

S62_trit → lesson_s62_trit(x u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

S61_flip   ·   69648   ·   CircuitMeter.flip

S61_same   ·   4637   ·   CircuitMeter.same

S61_sum   ·   4637   ·   CircuitMeter.sum

S62_equal   ·   4637   ·   CubeMeter.equal

S62_opp   ·   69648   ·   CubeMeter.opp

S62_trit   ·   69648   ·   CubeMeter.trit
