# Eine Zweitermrekursion umkehren

Aktualisiere ein Paar mit Produkt und Differenz und kehre mit dem gespeicherten Wert zurück.

## Versuch

Nutze denselben Faktor für Vorwärts- und Rückwärtsschritt.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Mit Faktor 3 wird aus 4,5 das Paar 7,4. Dreimal 4 weniger 7 ergibt wieder 5.

## Voraussetzungen

Phase 2 schaltet das Paar weiter. Produkte und Differenzen gelten modulo 2 hoch 64.

## Grenzen

Positivität und monotones Wachstum in den ganzen Zahlen sind nicht vorausgesetzt.

## Reihenfolge und Breite

C61_vietaFirstWord → lesson_c61_vietaFirstWord(phase u64, scale u64, a u64, b u64) → u64

C61_vietaReverseWord → lesson_c61_vietaReverseWord(scale u64, a u64, b u64) → u64

C61_vietaSecondWord → lesson_c61_vietaSecondWord(phase u64, a u64, b u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

C61_vietaFirstWord   ·   14929   ·   VietaEngine.vietaFirstWord

C61_vietaReverseWord   ·   5733   ·   VietaEngine.vietaReverseWord

C61_vietaSecondWord   ·   5733   ·   VietaEngine.vietaSecondWord
