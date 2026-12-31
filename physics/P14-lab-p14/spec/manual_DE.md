# Péclet-Grenze und Verstärkung

Bei zentralen Differenzen unterscheiden sich die Grenzen für beschränkte Fouriermoden und für den Erhalt der Nichtnegativität.

## Ablauf

Ordne x,y,z in Strömungsrichtung. Ziehe 2dy+vz vom Ergebnis (d+v)x+qy+dz von sumWord in einem breiteren vorzeichenbehafteten Typ ab. Teile durch q.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für q=9, d=2, v=3 gilt qd=2v². Mit einer Eins nur am stromabwärtigen Punkt entsteht der Zähler −1.

## Voraussetzungen

Für ein gleichmäßiges Gitter seien q>0 und d,v nichtnegativ. Monotonie verlangt q≥2d und d≥v. Die Verstärkung aller rational parametrisierten Moden beträgt höchstens eins genau dann, wenn q≥2d und qd≥2v².

## Grenzen

Ein expliziter Schritt. sumWord nutzt insgesamt 48 Eingabebits und 32 Ausgabebits. Geprüft wurde mit Stichproben und Polynomvergleich. Die Modengrenze allein garantiert kein Maximumprinzip.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

modeWord → copull_transport_mode(q u8, d u8, v u8) → u8

orderWord → copull_transport_monotone(q u8, d u8, v u8) → u8

sumWord → copull_transport_sum(q u8, d u8, v u8, x u8, y u8, z u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Transport  ·  114 Konstanten
