# Fluss und Leistung im Yee-Gitter

Elektrisches und magnetisches Feld versetzt fortschreiben. Divergenz und die Arbeit der Ströme getrennt verfolgen.

## Ablauf

Erst W=dE+h(curl⁻B−J) bilden. Für die Zähler dW und d²B−h curl⁺W den gemeinsamen Nenner mit d² multiplizieren.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für d=2 und h=1 vervierfacht sich der Divergenzzähler. Ein Nullwert bleibt null.

## Voraussetzungen

Permittivität, Permeabilität und Gitterweite eins. Beim Schritt h/d mit d>0 erfordert der Flusserhalt vertauschbare Verschiebungen. Die Gesamtbilanz braucht eine geschlossene Zellliste.

## Grenzen

Die Bilanz enthält ein Produkt der Magnetfelder benachbarter Halbschritte. Positivität und Stabilität sind gesondert zu prüfen. C99 verarbeitet einzelne Ziffern.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

ampWord → copull_yee_drive(d u8, h u8, e u8, j u8) → u32

curlWord → copull_yee_curl(h u8, a u8, b u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Yee  ·  238 Konstanten
