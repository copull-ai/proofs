# Geradenbindung und Arbeit

Den Versuchspunkt auf eine Gerade projizieren. Die Arbeit des äußeren Impulses und der entfernte Normalanteil werden getrennt bilanziert.

## Ablauf

Den Zähler dx−(n·x−c)n bilden, durch d normieren und die Abstandsquadrate zu anderen zulässigen Punkten vergleichen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für n=(1,1) und c=2 liegt (2,0) am nächsten bei (3,1). Der quadratische Abstand ist 2, bei (1,1) dagegen 4.

## Voraussetzungen

Masse und Schrittweite eins, feste Normale n und Gerade n·p=c mit d=n·n>0. Für die Ortsprojektion gilt c, für die Geschwindigkeit null.

## Grenzen

Verwende für Geschwindigkeitsänderungen den aktuellen Nenner. Multipliziere ihn und den Zähler der Geradenkonstante je Schritt mit d. Ab Schritt eins gilt die Bindung auch bei unzulässigem Start. Gekrümmte oder bewegte Bindungen und allgemeine Stöße sind ausgeschlossen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

blendWord → copull_guide_blend(a u8, b u8, x u8, c u8) → u32

mixedWord → copull_guide_mixed(a u8, b u8, y u8) → u32

weightWord → copull_guide_weight(a u8, b u8, c u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Guide  ·  192 Konstanten
