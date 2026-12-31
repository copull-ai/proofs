# Verdopplungsschwelle der Wirbelstärke

Aus zwei Messwerten ergibt sich, ob jeder zulässige Folgewert höchstens das Doppelte des aktuellen Maximums erreicht.

## Ablauf

Ein positives q wird als q−1 übergeben. Bei festem q behält man jeweils das Maximum aus hW und dem bisherigen Spitzenwert.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für W=4 und q=12 ergibt h=3 den Zähler 96. Bei h=4 steigt er auf 112 und übertrifft die Grenze 96.

## Voraussetzungen

W ist der größere Betrag eines gleichzeitig gemessenen Paars. Für alle ganzzahligen Zähler 0≤z≤qW+hW² gilt genau dann z≤2qW, wenn hW≤q. Auch Zähler, die keine Vielfachen von q sind, zählen mit.

## Grenzen

Zwei Messpunkte müssen das räumliche Maximum nicht erfassen. Das Wachstum wird wie angegeben beschränkt vorausgesetzt. Über Singularitäten wird nicht entschieden.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

growthWord → copull_vortex_growth(omega u8, step u8, scale_minus_one u16) → u32

maximumWord → copull_vortex_maximum(x u8, y u8) → u8

observeWord → copull_vortex_observe(peak u16, omega u8, step u8) → u16

safeWord → copull_vortex_safe(peak u16, scale_minus_one u16) → u8

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  VortexClock  ·  51 Konstanten
