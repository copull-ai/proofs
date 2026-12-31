# Wahrscheinlichkeit und Strom an zwei Orten

Den Verlust an einem Ort mit dem Zufluss am anderen abgleichen und das komplexe Skalarprodukt verfolgen.

## Ablauf

Setze t=d²−a²−b², r=2da, s=2db und D=d²+a²+b². Aktualisiere die komplexen Amplituden x,y zu ((t−ir)x−isy, (t+ir)y−isx)/D.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Ein Schritt mit d=b=1 und a=0 überführt die Amplituden (1,0) in (0,−i).

## Voraussetzungen

In jedem Schritt gilt ein fester reeller symmetrischer Hamiltonoperator mit Spur null. Die skalierten Koeffizienten sind a/d und b/d mit d>0.

## Grenzen

Die Wahrscheinlichkeiten allein bestimmen die Phase nicht. Die Phasengenauigkeit in kontinuierlicher Zeit bleibt offen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

radiusWord → copull_dimer_radius(d u8, a u8, b u8) → u32

squareWord → copull_dimer_square(a u8, x u8) → u32

transferWord → copull_dimer_transfer(d u8, b u8, x u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Dimer  ·  197 Konstanten
