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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C66_lcmBothWord   ·   4637   ·   LcmMonitor.lcmBothWord

C66_lcmEvenWord   ·   69648   ·   LcmMonitor.lcmEvenWord

C66_lcmUpperWord   ·   4637   ·   LcmMonitor.lcmUpperWord
