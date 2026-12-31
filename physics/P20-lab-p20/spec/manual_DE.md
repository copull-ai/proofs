# Jacobi-Niveau und einschließender Quader

Die Bilanz im rotierenden System und die Schrittweite begrenzen die Bahn eines Probekörpers.

## Ablauf

Begrenze die Koordinatenänderungen auf 1,1,7. Addiere im Achsenbeispiel für jeden Hauptkörper mit aufeinanderfolgenden Abständen r,s und k=4608 die Werte sourceWord(k,s,r) und sourceWord(k,s,s). Ziehe vom Gesamtwert das Geschwindigkeitsquadrat ab.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Auf der Achse sind die Abstände im Ruhezustand bei z=7 je 25. Bei z=0 und Tempo 672 sind sie 24, das Niveau bleibt gleich. Der Abstand zur Randschranke beträgt 114156.

## Voraussetzungen

Vorausgesetzt sind die diskreten Gradientengleichungen des kreisförmigen eingeschränkten Dreikörperproblems mit positivem Nenner und positiven Abständen. Im Beispiel liegen die Hauptkörper bei x=±24, die Winkelgeschwindigkeit ist 35 und jeder Kehrwert des Abstands hat den Faktor 2Gm=135475200.

## Grenzen

Der Anfangspunkt liegt im offenen Quader mit Halbbreiten 54,36,36. Die Randzone darf nicht übersprungen werden. Existenz und Eindeutigkeit des impliziten Schritts bleiben offen.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

sourceWord → copull_jacobi_source(k u16, r u8, s u8) → u32

speedWord → copull_jacobi_speed(v u16) → u32

spinWord → copull_jacobi_spin(w u8, x u8) → u32

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  Jacobi  ·  246 Konstanten
