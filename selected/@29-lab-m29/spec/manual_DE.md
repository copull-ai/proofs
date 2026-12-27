# Drei Ausgänge aus zwei Beobachtungen

Ignoriere die zweite Beobachtung bei erstem Wert null. Sonst unterscheide null und ungleich null.

## Versuch

Liste die vier Paare aus null und ungleich null auf.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Die Paare 0,0 und 0,1 liefern 0. Aus 1,0 und 1,1 werden 1 und 2.

## Voraussetzungen

Halte die Reihenfolge fest und verwende die Ausgaben 0, 1 und 2.

## Grenzen

Beträge und vollständige Historie sind nicht rekonstruierbar.

## Reihenfolge und Breite

C63_echoReadWord → lesson_c63_echoReadWord(hi u64, lo u64) → u64

C63_echoShareWord → lesson_c63_echoShareWord(left u64, right u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C63_echoReadWord   ·   4637   ·   OrderedMonitor.echoReadWord

C63_echoShareWord   ·   4637   ·   OrderedMonitor.echoShareWord
