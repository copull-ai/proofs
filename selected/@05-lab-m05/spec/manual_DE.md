# Umkehrbare Schlüssel für zwei Zeilen

Gib zwei Zeilen mit je 31 Elementen einen Schlüssel und rekonstruiere Zeile und Position.

## Versuch

Dekodiere 31 und 32 und prüfe den Sprung zum ersten Index.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Die zweite Zeile beginnt bei 1 plus 31, also 32.

## Voraussetzungen

Indizes liegen zwischen 1 und 31. Das Zeilenbit ist 0 oder 1.

## Grenzen

Schlüssel 0 ist ungültig. Das Zeilenbit allein genügt nicht zur Prüfung.

## Reihenfolge und Breite

C68_arcBaseWord → lesson_c68_arcBaseWord(k u64) → u64

C68_arcGoalWord → lesson_c68_arcGoalWord(k u64) → u64

C68_arcLeftWord → lesson_c68_arcLeftWord(k u64) → u64

C68_arcRightWord → lesson_c68_arcRightWord(k u64) → u64

C69_pairIndexWord → lesson_c69_pairIndexWord(code u64) → u64

C69_pairKeyWord → lesson_c69_pairKeyWord(index u64, side u64) → u64

C69_pairSwapWord → lesson_c69_pairSwapWord(code u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C68_arcBaseWord   ·   69648   ·   PowerArc.arcBaseWord

C68_arcGoalWord   ·   69648   ·   PowerArc.arcGoalWord

C68_arcLeftWord   ·   69648   ·   PowerArc.arcLeftWord

C68_arcRightWord   ·   69648   ·   PowerArc.arcRightWord

C69_pairIndexWord   ·   69648   ·   PowerClassification.pairIndexWord

C69_pairKeyWord   ·   4637   ·   PowerClassification.pairKeyWord

C69_pairSwapWord   ·   69648   ·   PowerClassification.pairSwapWord
