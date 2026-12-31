# Fläche und Verlet-Invariante

Den Oszillator vorwärts und rückwärts verfolgen. Trotz Flächentreue kann die Position bei einem Grenzschritt unbeschränkt wachsen.

## Ablauf

Für d=2s² erst w=v−tq, dann Q=dq+tw und V=dw−tQ berechnen. Beide neuen Zähler haben den Nenner d.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei s=t=1 wird (2,0) zu (1,−3). Beide Werte der Form sind 12. Bei t=2s entfällt der Ortsterm.

## Voraussetzungen

Masse und Eigenkreisfrequenz eins. Für s>0, v=2sp und feste Schrittweite t/s ist die erhaltene Form (4s²−t²)q²+v² bei t<2s positiv definit.

## Grenzen

Im positiv definiten Bereich hat die physikalische Energie zeitunabhängige Schranken. Innerhalb dieser Grenzen darf sie schwanken.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

kickWord → copull_verlet_kick(t u8, x u8) → u16

scaleWord → copull_verlet_scale(s u8, x u8) → u32

stableWord → copull_verlet_stable(s u8, t u8) → u8

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Verlet  ·  180 Konstanten
