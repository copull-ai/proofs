# Impuls an einer Fluid-Struktur-Grenze

Einen Fluidimpuls auf zwei Knoten verteilen. Impulsausgleich und Energieverlust beim Kontakt getrennt prüfen.

## Ablauf

Setze für die vorläufigen Geschwindigkeiten (F,S,T)/D die Werte j=dF−aS−bT und I=d²+a²+b². Nach dem Abgleich lauten die Zähler I(F,S,T)+(−dj,aj,bj) und der Nenner ID.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei a=2, b=3 und j=−27 addieren sich die Korrekturen (135,−54,−81) zu null.

## Voraussetzungen

Ein Fluidpfropfen und zwei Knoten mit Einheitsmassen und Einheitsfeder. Es gilt nur die Normalrichtung mit a,b≥0 und d=a+b>0.

## Grenzen

Trotz verschwindender virtueller Arbeit nach dem Abgleich kann dabei Energie verloren gehen. Tangentialbewegung und bewegte Geometrie bleiben außen vor.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

inertiaWord → copull_fsi_inertia(a u8, b u8, x u8) → u32

loadWord → copull_fsi_load(a u8, x u8) → u32

resultantWord → copull_fsi_resultant(a u8, b u8, x u8) → u32

springWord → copull_fsi_spring(x u8, y u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Coupling  ·  256 Konstanten
