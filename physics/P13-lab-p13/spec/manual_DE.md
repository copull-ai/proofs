# Wärmeaustausch und Carnot-Grenze

Wärmeaustausch mit einem Referenzbad ausgleichen und die Wirkungsgradgrenze zweier Bäder mit ganzen Zahlen prüfen.

## Ablauf

Bei positiver Wärmezufuhr x+y die Arbeit und die abgegebene Wärme ändern und beide Produkte vergleichen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei c=3, d=2, x=2, y=3 sind beide Produkte 6, der Wirkungsgrad ist 2/5. Arbeit 3 bei gleicher Zufuhr überschreitet die Grenze.

## Voraussetzungen

Die absoluten Temperaturen sind c und c+d, die Arbeit x, die abgegebene Wärme y. Für c>0 und x+y>0 ist cx ≤ dy gleichwertig mit der Wirkungsgradgrenze.

## Grenzen

Vorausgesetzt sind reversible Vergleichsmaschinen, Skalierung, Zusammensetzung und der Kelvin-Planck-Grundsatz. Die Voraussetzungen sind an der Anlage zu klären.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

checkWord → copull_engine_bound(c u8, d u8, x u8, y u8) → u8

heatWord → copull_engine_input(x u8, y u8) → u16

pairWord → copull_engine_product(a u8, b u8) → u16

scaleWord → copull_engine_weight(a u8, b u8, t u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Engine  ·  99 Konstanten
