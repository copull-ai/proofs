# Streuung in zwei Richtungen

Dasselbe Modell erklärt die Anpassung von Leitungen und die Reflexion in Schallrohren.

## Ablauf

Vom gemeinsamen Wert jede einfallende Amplitude abziehen. Die Summen der Amplitudenquadrate geteilt durch die jeweilige Impedanz vergleichen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei l=1, r=3 und Eingängen 4,0 erhält man 2,6. Die Leistungsbilanz lautet 16=4+12.

## Voraussetzungen

Für positive reelle Impedanzen l,r und einfallende Wellen x,y gilt auf beiden Seiten der Wert 2(rx+ly)/(l+r).

## Grenzen

Der Übergang ist linear, verlustfrei und dispersionsfrei bei gleichen Umlaufzeiten. Passive Abschlüsse erfordern Reflexionsbeträge bis eins. Für die Akustik gelten ebene Wellen und gleiche Querschnitte.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

matchWord → copull_line_match(l u8, r u8) → u8

nodeWord → copull_line_junction(l u8, r u8, x u8, y u8) → u32

passiveWord → copull_line_passive(d u8, m u8) → u8

spanWord → copull_line_span(l u8, r u8, x u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Junction  ·  204 Konstanten
