# Diskreter H-Satz für vier Richtungen

Ein gegenläufiges Paar wechselt an einem Gitterpunkt die Achse. Masse und Impuls bleiben erhalten, H wächst nicht.

## Ablauf

Die ganzen Produkte ∏ fᶠ vor und nach der Kollision vergleichen. Null hoch null wird als eins gewertet.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei 2,2,0,0 → 1,1,1,1 bleibt die Anzahl 4 und der Impuls null. Das Produkt sinkt von 16 auf 1.

## Voraussetzungen

Die vier Bytewerte zählen gleiche Massen. Nur wenn a,b ≥ 2 und c,d < 255 und (a−1)(b−1) ≥ (c+1)(d+1), wechselt das Paar.

## Grenzen

Lokale Kollision bei gleichen Gewichten. Das Produktkriterium ist hinreichend. Transport zwischen Zellen und allgemeine Relaxation bleiben offen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

creditWord → copull_lattice_credit(x u8) → u8

debitWord → copull_lattice_debit(x u8) → u8

gateWord → copull_lattice_gate(a u8, b u8, c u8, d u8) → u8

massWord → copull_lattice_mass(a u8, b u8, c u8, d u8) → u16

pairWord → copull_lattice_pair(x u8, y u8) → u16

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  GasLattice  ·  107 Konstanten
