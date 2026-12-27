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

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

S60_digit   ·   69648   ·   SignalMeter.digit

S60_disjoint   ·   69648   ·   SignalMeter.disjoint

S60_encode   ·   4637   ·   SignalMeter.encode
