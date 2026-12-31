# Wärme auf einem periodischen Gitter

Eine Dreipunktformel erhält die Wärmesumme. Unter welchen Bedingungen bleiben alle Werte im anfänglichen Temperaturbereich?

## Ablauf

Drei Zellen zyklisch durchlaufen und die Zählersumme mit dem q-Fachen der bisherigen Summe vergleichen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Mit k=1, c=2 und Werten 0,8,0 ergeben sich die Zähler 8,16,8. Nach Division durch 4 ist die Summe von 2,4,2 wieder 8.

## Voraussetzungen

Zellen im Ring haben die gleiche Wärmekapazität. Für einheitliche nichtnegative Gewichte k und c gilt q = 2k + c > 0. Der Zähler ist k(l+r)+cx.

## Grenzen

Keine Wärmequellen. Index i bezeichnet zum Schritt t die Stelle i+t. Der 40-Bit-Zelleingang wurde mit Stichproben und durch Polynomvergleich geprüft.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

cellWord → copull_thermal_cell(k u8, c u8, left u8, center u8, right u8) → u32

guardWord → copull_thermal_bound(q u16, k u8) → u8

massWord → copull_thermal_weight(k u8, c u8) → u16

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Thermal  ·  93 Konstanten
