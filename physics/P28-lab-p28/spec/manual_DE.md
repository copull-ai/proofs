# Amplitudendämpfung mit Hilfssystem

Die verbleibende Amplitude und die übertragene Wahrscheinlichkeit verfolgen. Den Randzustand des Hilfssystems prüfen.

## Ablauf

Restamplitude (u²−v²)/d und Übergangswahrscheinlichkeit (2uv)²/d² einsetzen. Das Gewicht mit d² multiplizieren.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei u=2 und v=1 gehen 16/25 vom oberen Niveau über und 9/25 bleiben dort.

## Voraussetzungen

Pro Zweiniveaublock gilt d=u²+v²>0. Eingaben sind endliche Summen äußerer Produkte mit beliebigen Hilfsindizes.

## Grenzen

Die ganzzahlige Darstellung durch äußere Produkte ist eine Voraussetzung. Bei Restamplitude null gehen die Nebendiagonaleinträge verloren.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

armWord → copull_relax_arm(u u8, x u8) → u32

decayWord → copull_relax_decay(u u8, v u8, x u8) → u32

scaleWord → copull_relax_scale(u u8, v u8, x u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Relax  ·  227 Konstanten
