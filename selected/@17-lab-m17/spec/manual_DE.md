# Test der offenen Halbperiode

Prüfe einen verdoppelten Schritt durch Subtraktion und Vergleich ohne ihn zu speichern.

## Versuch

Bestimme mit den Funktionen aus Blatt 16 den letzten Schritt für gerade und ungerade Perioden.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Schritt 4 ist für Periode 8 gesperrt und für 9 zulässig.

## Voraussetzungen

Geschwindigkeit und Schritt sind nichtnegativ. Die Mitte selbst ist ausgeschlossen.

## Grenzen

Der diskrete Vergleich liefert keine kontinuierliche Umkehrzeit.

## Reihenfolge und Breite

S58_count → lesson_s58_count(length u64, position u64) → u64

S58_middle → lesson_s58_middle(speed u64, step u64) → u64

S58_tick → lesson_s58_tick(j u64) → u64

S58_top → lesson_s58_top(x u64) → u64

S58_turn → lesson_s58_turn(x u64) → u64

S58_undo → lesson_s58_undo(newpos u64, speed u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

S58_count   ·   4637   ·   RaceClock.count

S58_middle   ·   4637   ·   RaceClock.middle

S58_tick   ·   69648   ·   RaceClock.tick

S58_top   ·   69648   ·   RaceClock.top

S58_turn   ·   69648   ·   RaceClock.turn

S58_undo   ·   4637   ·   RaceClock.undo
