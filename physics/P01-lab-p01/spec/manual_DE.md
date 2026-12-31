# Begrenzung und gewichtete Quadratsumme

Energie und Enstrophie werden entlang derselben Folge begrenzter Amplituden bilanziert.

## Ablauf

Begrenzen Sie x und y auf a und b. Vergleichen Sie den Verlust mit den beiden gewichteten Quadratedifferenzen. Die Grenzen dürfen sich je Schritt ändern.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Der Schritt 1/8 führt von 8,4 nach 7,2. Der erste Wert sinkt von 80 auf 53, der zweite von 128 auf 65.

## Voraussetzungen

Für nichtnegative Amplituden gilt x² + k y². Bei normierten Moden der Wellenzahlen eins und zwei ergibt Gewicht 1 die doppelte Energie, Gewicht 4 die doppelte Enstrophie.

## Grenzen

Die explizite Diffusionsdeutung verlangt denselben Schritt s/q mit positivem q, q(x−a)=sx und q(y−b)=4sy. Vorzeichenwechsel und Modenkopplung bleiben außen vor.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

capWord → copull_modal_cap(amplitude u8, cap u8) → u8

measureWord → copull_modal_measure(weight u8, low u8, high u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  ModalHeat  ·  50 Konstanten
