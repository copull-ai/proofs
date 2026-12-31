# Strömungshöhe und Randextrema im Stromfaden

Lokale Bedingungen bestimmen, wann Strömungshöhe und Durchflussbetrag bei wechselndem Querschnitt erhalten bleiben.

## Ablauf

Berechnen Sie je Querschnitt 2p+v² und Av. Vergleichen Sie jedes Potenzial mit beiden Randwerten.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Flächen 1,2 und Potenziale 0,4,6 liefern die Geschwindigkeiten 4,2. Bei Drücken 1,7 ergeben sich jeweils doppelte Höhe 18 und Durchfluss 4.

## Voraussetzungen

Die Querschnitte sind positiv und im Einheitsabstand angeordnet. Mit Druck je Dichte p und Geschwindigkeit v gelte für Nachbarn 2p+v(v+w)=2q+w(v+w).

## Grenzen

Innen gilt flächengewichtete Harmonie. Der Betrag der Potenzialdifferenz benachbarter Punkte ist die Geschwindigkeit. Schwerkraft und Reibungsverluste sind ausgeschlossen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

crestWord → copull_bernoulli_crest(old u8, potential u8) → u8

fluxWord → copull_bernoulli_flux(area u8, speed u8) → u32

headWord → copull_bernoulli_head(pressure u16, speed u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  StreamTube  ·  67 Konstanten
