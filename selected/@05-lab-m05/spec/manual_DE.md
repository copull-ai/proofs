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

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

C68_arcBaseWord   ·   69648   ·   PowerArc.arcBaseWord

C68_arcGoalWord   ·   69648   ·   PowerArc.arcGoalWord

C68_arcLeftWord   ·   69648   ·   PowerArc.arcLeftWord

C68_arcRightWord   ·   69648   ·   PowerArc.arcRightWord

C69_pairIndexWord   ·   69648   ·   PowerClassification.pairIndexWord

C69_pairKeyWord   ·   4637   ·   PowerClassification.pairKeyWord

C69_pairSwapWord   ·   69648   ·   PowerClassification.pairSwapWord
