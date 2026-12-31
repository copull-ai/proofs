# Magnetischer Fluss durch bewegte Flächen

Fluss und Kreuzhelizität einer verformten Materialfläche zeigen, warum Flächenvektor und Magnetfeld verschieden transformiert werden.

## Ablauf

Vor der Division durch die Determinante (Ab)·((cof A)a) mit J(b·a) vergleichen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Für A=diag(2,1,1) und a=b=(1,0,0) ist der Zähler 2. Division durch J=2 ergibt den Fluss 1.

## Voraussetzungen

Bei Deformationsgradient A und J=det A>0 wird a zu (cof A)a und das Magnetfeld b zu Ab/J.

## Grenzen

Die Verformung entspreche idealer Induktion, die Referenzzellen seien gleich groß. Für die gesamte Kreuzhelizität nutzt der Beweis den zurückgezogenen Impuls K×b+grad φ, ein divergenzfreies Referenzfeld b und ein geschlossenes Gitter.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

axialWord → copull_mhd_axial(z u8, w u8) → u16

minorWord → copull_mhd_minor(a u8, b u8, x u8, y u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Frozen  ·  286 Konstanten
