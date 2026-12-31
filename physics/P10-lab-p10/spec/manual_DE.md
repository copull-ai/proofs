# Verdünnungsfächer und Vakuum

Lies zwei Charakteristiken am selben Ort und bestimme die Grenze zur Dichte null.

## Ablauf

Begrenze x bei t>0 auf [ta,tb] und [tc,td] und nenne die Werte A und B. Die Dichte beträgt (B−A)/(2t), die Geschwindigkeit (A+B)/(2t). Die Funktionen liefern die Zähler.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Die Fächer von 1 bis 4 und 4 bis 7 treffen sich zur Zeit 3 an Position 12. Dort ist die Dichte null.

## Voraussetzungen

Der Druck ist ein Drittel der dritten Potenz der Dichte. Es gelten t>0, x≥0 und für die Fächerränder 0≤a≤b, 0≤c≤d mit a<c und b<d.

## Grenzen

Der Nachweis gilt für Fächerwerte und zulässige Charakteristiken. Existenz und Eindeutigkeit allgemeiner schwacher Lösungen, eindeutige Geschwindigkeit im Vakuum und Ableitungen am Fächerrand bleiben offen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

densityWord → copull_fan_density(a u16, b u16) → u16

lowerWord → copull_fan_lower(lower u16, x u16) → u16

scaleWord → copull_fan_scale(t u8, invariant u8) → u16

slopeWord → copull_fan_slope(a u16, b u16) → u8

upperWord → copull_fan_upper(upper u16, x u16) → u16

velocityWord → copull_fan_velocity(a u16, b u16) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Isentrope  ·  83 Konstanten
