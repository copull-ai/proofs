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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C61_vietaFirstWord   ·   14929   ·   VietaEngine.vietaFirstWord

C61_vietaReverseWord   ·   5733   ·   VietaEngine.vietaReverseWord

C61_vietaSecondWord   ·   5733   ·   VietaEngine.vietaSecondWord
