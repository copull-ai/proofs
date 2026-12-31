# Virtuelle Arbeit im beidseitig fixierten Stab

Die Beiträge der Elemente addieren und eine Verschiebung bestimmen, die die Steifigkeitsschranke erreicht.

## Ablauf

Die Last mit der Adjunkten multiplizieren und D=k(k+2c) als Nenner führen. Bei gleichen Verschiebungen entfällt der mittlere Beitrag.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für k=2 und c=3 ergibt die Last (5,0) die Verschiebung (25,15)/16.

## Voraussetzungen

Drei linear elastische Stabelemente und zwei freie Knoten. Außen gilt jeweils k>0, in der Mitte c≥0. Die Lasten sind quasistatisch.

## Grenzen

Bei verschwindender Determinante ist die Verschiebung nicht eindeutig. Für die kumulierte Last sind genügend Stellen nötig.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

bondWord → copull_bar_bond(c u8, x u8) → u32

diagonalWord → copull_bar_diagonal(k u8, c u8, x u8) → u32

divisorWord → copull_bar_determinant(k u8, c u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Bar  ·  180 Konstanten
