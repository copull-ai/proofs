# Advektion und ihr Kausalbereich

Ändere den Aufwindkoeffizienten um eins und prüfe, wann alle zulässigen Eingaben im Bereich bleiben.

## Ablauf

Setze q auf 4, variiere k von 3 bis 5 und lies Freigabe und zentralen Beitrag.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Beginne mit q=4, k=5 und den Folgen (1,0,1,…) und (0,1,0,…). Nach drei Schritten hat die erste Folge bei Index 0 den Zähler (2k−q)³=216 und den Nenner q³=64.

## Voraussetzungen

Die Richtung ist pro Zeitschritt räumlich einheitlich. Nutze einen positiven Nenner q, einen nichtnegativen Zähler k und eine anfangs gültige Marke.

## Grenzen

Der Test sagt keine Divergenz jeder einzelnen Eingabe voraus. Die Nenner mehrerer Schritte sind mathematische ganze Zahlen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

centerWord → copull_cfl_center(q u8, k u8, same u8, opposite u8) → u16

guardWord → copull_cfl_guard(active u8, q u8, k u8) → u8

sumWord → copull_cfl_sum(center u16, k u8, upstream u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Reach  ·  94 Konstanten
