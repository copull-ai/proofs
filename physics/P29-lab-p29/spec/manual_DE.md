# Offenes Toda-Gitter mit drei Plätzen

Zwei Matrixfaktoren vertauschen und das charakteristische Polynom durch die neue Zerlegung verfolgen.

## Ablauf

Setze vorwärts A=x+u und C=xy+Av. Ersetze die fünf Zähler zum Nenner D durch (A²C,C²,Axyz,Cyu,A²zv) und den Nenner durch ACD.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Aus fünf Einsen entsteht in einem Vorwärtsschritt (12,9,2,3,4)/6.

## Voraussetzungen

Die offene Quotienten-Differenzen-Rekursion startet mit fünf positiven Werten x,y,z,u,v. Die Richtung ist je Schritt wählbar.

## Grenzen

Die Richtung ist aus dem Spektrum allein nicht bestimmbar. Singuläre Pivots und allgemeine zeitkontinuierliche Systeme sind ausgenommen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

bondWord → copull_toda_bond(x u8, y u8) → u32

edgeWord → copull_toda_edge(x u8, u u8, y u8) → u32

pivotWord → copull_toda_pivot(x u8, u u8, y u8, v u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Toda  ·  233 Konstanten
