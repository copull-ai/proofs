# Brechung und Grenzwinkel

Ein ganzzahliger Vergleich trennt Durchgang, Tangentialfall und Totalreflexion an parallelen Flächen.

## Ablauf

Bei p=d sofort anhalten. Sonst steht positives Δ=m²d−n²p für Durchgang, null für tangentialen Stopp und negatives Δ für Totalreflexion. modeWord liefert dafür 0,1,2 und marginWord den Betrag von Δ.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für n=3, m=2 und d=9 ergeben p=3,4,5 der Reihe nach Δ=9,0,−9.

## Voraussetzungen

In isotropen Medien gelten positive Brechzahlen n,m in derselben Einheit. Für den Winkel θ zum Lot sei sin²θ=p/d mit 0≤p≤d und d>0.

## Grenzen

Bei p=d endet der Ablauf schon anfangs im Tangentialfall. Amplituden, Transmissionsgrad, Laufzeit und Wahl der nächsten Fläche bleiben offen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

capacityWord → copull_optics_square(n u8, p u8) → u32

domainWord → copull_optics_domain(n u8, p u8, m u8, d u8) → u8

marginWord → copull_optics_gap(n u8, p u8, m u8, d u8) → u32

modeWord → copull_optics_mode(n u8, p u8, m u8, d u8) → u8

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Snell  ·  204 Konstanten
