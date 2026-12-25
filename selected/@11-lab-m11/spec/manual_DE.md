# Verkettung in sieben Restklassen

Ordne zwei Wörter sieben Restklassen zu und verfolge eine Summe mit Gewicht vier.

## Versuch

Wähle eine Eingabe kleiner oder gleich 2⁶⁴−8. Erhöhe nur diese um 7 und prüfe, ob alle drei Ergebnisse gleich bleiben.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Die Eingaben 2 und 1 liefern die gewichtete Summe 9 mit Rest 2.

## Voraussetzungen

Die Vertreter liegen zwischen 0 und 6. Eingaben sind vorzeichenlose 64-Bit-Wörter.

## Grenzen

Ein vorheriger Wortüberlauf kann den Rest verändern.

## Reihenfolge und Breite

B52_key64 → lesson_b52_key64(x u64) → u64

B52_op64 → lesson_b52_op64(y u64, x u64) → u64

B52_pull64 → lesson_b52_pull64(y u64, x u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

B52_key64   ·   69648   ·   Rotor.key64

B52_op64   ·   4637   ·   Rotor.op64

B52_pull64   ·   4637   ·   Rotor.pull64
