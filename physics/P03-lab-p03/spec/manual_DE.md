# Divergenzfreie Projektion auf einem Dreieck

Drei Kantenwerte erhalten einen gemeinsamen Zähler. Druckgradient und Orthogonalität werden ganzzahlig geprüft.

## Ablauf

Bilden Sie A=2z+y, B=2x+z, C=2y+x als Druckzähler. Prüfen Sie 3x+A=S+B und die beiden zyklischen Gleichungen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Aus 8,2,1 folgen S=11 und die Druckzähler 4,17,12. Die skalierten Reste 13,−5,−8 ergeben zusammen null.

## Voraussetzungen

Auf dem gerichteten Dreieck mit Einheitsgewichten beträgt die Projektion je Kante S/3 mit S=x+y+z. Der Rest steht senkrecht zu jedem divergenzfreien Testfluss.

## Grenzen

Ausgegeben wird der Zähler. Der Druck ist bis auf eine additive Konstante bestimmt. Andere Gebiete und Randbedingungen sind nicht abgedeckt.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

pickWord → copull_hodge_pick(control u8, at_zero u8, otherwise u8) → u8

pressureWord → copull_hodge_pressure(repeated u8, other u8) → u32

projectWord → copull_hodge_project(x u8, y u8, z u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  CycleHodge  ·  83 Konstanten
