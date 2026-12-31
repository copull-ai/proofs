# Zirkulation und Helizität auf zwei Schleifen

Zwei Schleifen teilen eine Rückkante. Die Prüfung entscheidet, welche Änderungen beide Umlaufsummen erhalten.

## Ablauf

X,Y,Z erst übernehmen, wenn x+p=X+q, y+p=Y+q und z+q=Z+p gelten. Sonst bleiben die alten Kanten erhalten.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Mit p=5 und q=2 erhält der Übergang von 1,3,7 zu 4,6,4 die Summen 8 und 10 sowie die Helizität 160. Eine 5 am Ende wird abgewiesen.

## Voraussetzungen

Die Umlaufsummen sind x+z und y+z. Werden sie vertauscht und auf die Kanten zurückgeführt, ergibt diese diskrete Rotation eine Helizität vom doppelten Produkt.

## Grenzen

Die Paarung setzt diese beiden festen Schleifen voraus. Aus der Helizität allein lassen sich beide Umlaufsummen nicht bestimmen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

checkWord → copull_kelvin_check(old u8, p u8, proposal u8, q u8) → u8

helicityWord → copull_kelvin_helicity(x u8, y u8, z u8) → u32

periodWord → copull_kelvin_period(forward u8, back u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  LinkedLoops  ·  67 Konstanten
