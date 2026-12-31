# Zentralkräfte und Flächensatz

Zwei aufeinanderfolgende Orte bestimmen die Flächengeschwindigkeit. Welche Impulse lassen sie unverändert?

## Ablauf

Setze c=d(2b−a)−kb+f. Das neue Zählerpaar (db,c) hat den Nenner dD. Prüfe (db)×c=d²(a×b)+d(b×f).

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Die Folge ab (1,0) und (0,1) kehrt für d=1, k=2, f=0 nach vier Schritten zum Anfangspaar zurück.

## Voraussetzungen

Mit positiven Nennern D und d und konstantem Zeitschritt h>0 liefern die Ortszähler a,b die Flächengeschwindigkeit (a×b)/(2hD²).

## Grenzen

Das Abstandsquadratgesetz verlangt r²=b·b, r>0 und kr³=dμh²D³. Der Flächensatz allein bestimmt die Bahn nicht.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

carryWord → copull_kepler_carry(d u8, x u8) → u16

forceWord → copull_kepler_force(d u8, k u8, a u8, b u8) → u32

radialWord → copull_kepler_radial(k u8, radius u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Kepler  ·  196 Konstanten
