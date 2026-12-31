# Quaternionenschritt für einen symmetrischen Kreisel

Ein Zahlenpaar bestimmt Mittelpunktschritt und Quaternionendrehung. Verfolgt werden das Drehimpulsquadrat und das orientierte Volumen.

## Ablauf

Zuerst a²+b²=d² prüfen, dann mit der Wirkung des Quaternions (u,0,0,v) vergleichen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für u=2 und v=1 wird (1,0,1) auf (3,4,5)/5 abgebildet. Beide Quadratlängen sind 2.

## Voraussetzungen

Mit d=u²+v², a=u²−v² und b=2uv wird (ax−by, ay+bx, dz) durch d>0 normiert.

## Grenzen

Für die Mechanik gelten Drehmoment null, zwei gleiche Hauptträgheitsmomente, u>0 und v/u=hω/2. Der Volumenvergleich nutzt dieselben Drehungen für alle Vektoren.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

axisWord → copull_top_axis(u u8, v u8, x u8) → u32

couplingWord → copull_top_coupling(u u8, v u8, x u8) → u32

diagonalWord → copull_top_diagonal(u u8, x u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Top  ·  197 Konstanten
