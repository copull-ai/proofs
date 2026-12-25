# Eine Ziffer zur Basis sieben anhängen

Prüfe Ziffer und Abstand getrennt und hänge anschließend die Ziffer an.

## Versuch

Multipliziere den bisherigen Wert mit sieben und addiere die geprüfte Ziffer.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Die Ziffer 6 an den Wert 5 angehängt ergibt 41. Die Ziffer 7 ist ungültig.

## Voraussetzungen

Ziffern reichen von 0 bis 6. Zulässige Abstände liegen zwischen 2 und 5.

## Grenzen

Nach einem Überlauf ist die ursprüngliche Ziffernfolge nicht eindeutig rekonstruierbar.

## Reihenfolge und Breite

S60_digit → lesson_s60_digit(x u64) → u64

S60_disjoint → lesson_s60_disjoint(distance u64) → u64

S60_encode → lesson_s60_encode(x u64, digit u64) → u64

## Prüfumfang

Dieses eigenständige Arbeitsblatt vergleicht den aus der Referenz erzeugten C-Code, die neue C99-Übung und Python-Ganzzahlen. Gezählt werden verschiedene Eingaben je Funktion. Der lokale Test vergleicht die letzten beiden auf einer eigenen endlichen Stichprobe. Der Ordner proof/ enthält die ursprünglichen Beweise. In receipts/originals.json stehen die beiden Bildprüfungen in Lean 4.36. Die Beweise gelten für den Originaltext. Der C99-Versuch ist separat auf Stichproben geprüft.

S60_digit   ·   69648   ·   SignalMeter.digit

S60_disjoint   ·   69648   ·   SignalMeter.disjoint

S60_encode   ·   4637   ·   SignalMeter.encode
