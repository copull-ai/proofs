# Satz von Tellegen und Knotenbilanz

Aus den Knotenströmen die Summe der Zweigleistungen bestimmen. Wann verschwindet sie für alle Potenziale?

## Ablauf

Berechne für jede Kante des gerichteten Dreiecks branchWord(a,b,i)−branchWord(0,0,i) in einem breiteren vorzeichenbehafteten Typ. Summiere die Terme (a−b)i und erhöhe zum Vergleich einen Strom um 1.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Mit Potenzialen 4,1,0 und Kreisstrom 2 ist die Summe 6+2−8=0. Ein erster Zweigstrom von 3 erhöht die Summe auf 3.

## Voraussetzungen

Jeden Knoten einmal zählen. Die Zweigspannung ist das Potenzial am Anfang minus dem am Ende. Abfluss zählt positiv.

## Grenzen

Eindeutige Bytekennungen erlauben bis zu 256 Knoten. Bei Einheitskapazität und mittleren Potenzialen wird die doppelte Energie bilanziert.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

branchWord → copull_circuit_branch(a u8, b u8, i u8) → u32

pointWord → copull_circuit_node(v u8, i u8) → u16

routeWord → copull_circuit_route(p u8, q u8, i u8) → u8

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Tellegen  ·  236 Konstanten
