# Erhaltung und Positivität bei zwei Geschwindigkeiten

Bilanziere Masse, Impuls und Energie aus geteilten Flüssen und prüfe positive innere Energie.

## Ablauf

Für u=v,w sind die Zähler nach links und rechts (a∓u)r(1,u,u²). Addiere den nach rechts laufenden Anteil des linken Nachbarn und den nach links laufenden des rechten. Teile durch 2a.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für a gleich 4, Gewicht 2 und Geschwindigkeit 3 sind die Massenzähler 2 und 14. Ihre Summe ist 16.

## Voraussetzungen

Es gelten Isentropenexponent 3 und Schrittverhältnis 1/a mit a>0. Beide Geschwindigkeiten 0≤v<w≤a haben dasselbe Gewicht r>0. Es gilt a+w<256. Die dritte Größe ist die doppelte Gesamtenergie.

## Grenzen

Für die Zeitbilanz müssen alle drei Erhaltungsgrößen zur nächsten Eingabe passen. Akustische Stabilität und erneute Quantisierung sind gesondert zu prüfen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

leftEnergy → copull_flux_west_energy(a u8, r u8, v u8) → u32

leftMass → copull_flux_west_mass(a u8, r u8, v u8) → u16

leftMomentum → copull_flux_west_momentum(a u8, r u8, v u8) → u32

rightEnergy → copull_flux_east_energy(a u8, r u8, v u8) → u32

rightMass → copull_flux_east_mass(a u8, r u8, v u8) → u16

rightMomentum → copull_flux_east_momentum(a u8, r u8, v u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  SplitFlow  ·  143 Konstanten
