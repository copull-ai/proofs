# Ruhendes Wasser über einer Stufe

Rekonstruiere die Tiefe an einer Stufe und ergänze den fehlenden Druck je Seite.

## Ablauf

Halte den Pegel fest und vergleiche die Kraft an der tieferen Seite vor und nach der Korrektur.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Pegel 5 über Bodenhöhen 1 und 3 ergibt beidseitig Tiefe 2. Der Zähler an der tieferen Seite steigt von 8 auf 32.

## Voraussetzungen

Starte in Ruhe mit festem Boden und nichtnegativen Tiefen aus einem gemeinsamen Wasserspiegel. Je Schritt gelten q>0 und die Ruhebilanzen. Zu- und Abfluss nutzen an jeder Fläche denselben Koeffizienten, beide Seiten denselben Schwerkraftfaktor.

## Grenzen

Ein trockener Scheitel kann zwei Becken trennen. Aus dem Gleichgewicht aller Kanten folgt dann kein gemeinsamer Pegel.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

crestWord → copull_lake_crest(b u8, c u8) → u8

depthWord → copull_lake_depth(h u8, b u8, c u8) → u8

fluxWord → copull_lake_flux(speed u8, depth u8) → u16

forceWord → copull_lake_force(h u8, d u8, e u8) → u32

levelWord → copull_lake_level(bottom u8, depth u8) → u16

sourceWord → copull_lake_source(h u8, d u8) → u16

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Lake  ·  89 Konstanten
