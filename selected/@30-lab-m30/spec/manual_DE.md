# Benachbarte Moduln

Betrachte eine Differenz in zwei Moduln und erkenne die durch das größte Wort dargestellte Null.

## Versuch

Setze den Subtrahenden auf null und die andere Eingabe auf das größte Wort. Vergleiche die beiden Moduln.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Die Zahl nach u ist die vorzeichenlose Bitbreite.

## Handrechnung

Das größte Wort minus null bleibt bei Wortsubtraktion unverändert. Im kleineren Modul ergibt sich null.

## Voraussetzungen

Die Moduln sind zwei hoch 64 und eins weniger.

## Grenzen

Nur ein Differenzrest wird beobachtet. Das Eingabepaar ist nicht eindeutig bestimmt.

## Reihenfolge und Breite

C64_duoMinusWord → lesson_c64_duoMinusWord(y u64, value u64) → u64

C64_duoPlusWord → lesson_c64_duoPlusWord(y u64, value u64) → u64

C64_duoUpperWord → lesson_c64_duoUpperWord(low u64, second u64) → u64

## Prüfumfang

Die unten stehenden Zahlen stammen aus dem archivierten Vergleich von erzeugtem C-Code, der C99-Übung und einer ganzzahligen Referenz. Gezählt werden unterschiedliche Eingaben je Funktion. Der lokale Test vergleicht die Übung mit einer ganzzahligen C99-Referenz an einer eigenen endlichen Stichprobe. Die beiden Lean-4.36.0-Prüfungen in receipts/originals.json betreffen die archivierten Quellen vor der redaktionellen Bearbeitung. Die Beweise gelten für die Lean-Quellen. Die Stichproben belegen keine Äquivalenz des C99-Codes für alle Eingaben.

C64_duoMinusWord   ·   4637   ·   CoupledFactor.duoMinusWord

C64_duoPlusWord   ·   4637   ·   CoupledFactor.duoPlusWord

C64_duoUpperWord   ·   4637   ·   CoupledFactor.duoUpperWord
