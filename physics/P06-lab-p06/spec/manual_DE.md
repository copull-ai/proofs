# Richtung einer stationären Stoßwelle

Kehre ein Stoßpaar um. Die drei Flüsse bleiben gleich, die Entropiebedingung trennt beide Richtungen.

## Ablauf

Gib zwei Tripel aus Dichte, Geschwindigkeit und skaliertem Druck ein. Prüfe die Flüsse und vertausche die Reihenfolge.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für (ρ,u,4p) gleich (1,2,2) und (2,1,10) ergeben Massenfluss, vierfacher Impulsfluss und doppelter Energiefluss auf beiden Seiten (2,18,12). Der Indikator 4pu² steigt von 8 auf 10.

## Voraussetzungen

Eindimensionales ideales Gas mit Isentropenexponent 2. Positive Dichte und Anströmgeschwindigkeit im selben Ruhesystem. Speichere den vierfachen Druck.

## Grenzen

Ein positiver gemeinsamer Massenfluss ist nötig. Ein Bezugssystemwechsel oder die Entstehung eines Stoßes wird nicht geprüft.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

entropyWord → copull_shock_entropy(r u8, P u8, s u8, Q u8) → u8

heatWord → copull_shock_weight(P u8, u u8) → u32

massWord → copull_shock_mass(rho u8, u u8) → u16

powerWord → copull_shock_energy(rho u8, u u8, P u8) → u32

thrustWord → copull_shock_momentum(rho u8, u u8, P u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Shock  ·  80 Konstanten
