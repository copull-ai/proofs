# Paritätsmarken zusammenführen

Verknüpfe Geradheitsmarken mit UND und behalte getrennt den größeren Wert.

## Versuch

Wähle zwei Zahlen und lies die Marken am niederwertigsten Bit ab.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Bei 8 und 9 ist die gemeinsame Marke 0 und das Maximum 9.

## Voraussetzungen

Übergib 1 für wahr und 0 für falsch.

## Grenzen

Das Maximum allein bestimmt das kleinste gemeinsame Vielfache nicht.

## Reihenfolge und Breite

C66_lcmBothWord → lesson_c66_lcmBothWord(old u64, flag u64) → u64

C66_lcmEvenWord → lesson_c66_lcmEvenWord(value u64) → u64

C66_lcmUpperWord → lesson_c66_lcmUpperWord(left u64, right u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

C66_lcmBothWord   ·   4637   ·   LcmMonitor.lcmBothWord

C66_lcmEvenWord   ·   69648   ·   LcmMonitor.lcmEvenWord

C66_lcmUpperWord   ·   4637   ·   LcmMonitor.lcmUpperWord
