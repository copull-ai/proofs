# Detailliertes Gleichgewicht und relative Entropie

Auch wechselnde Übergangsmatrizen erhalten die Masse und vergrößern die relative Entropie nicht, wenn sie dieselben Gleichgewichtsgewichte besitzen.

## Ablauf

Die Paare prüfen und den Zähler f des Dichteverhältnisses mit A multiplizieren. Jeden Faktor q im Nenner mitführen.

Im entpackten Ordner auf einem POSIX-System mit einem ISO-C99-Compiler ./verify.sh starten (kein Python erforderlich). Der Lauf prüft gespeicherte Fälle und weitere Grenzwerte. Hierfür wird Lean nicht benötigt.

## Rechenbeispiel

Bei Gewichten 1,1 und zwei Zeilen 1,1 wird aus 2,0 das Zählerpaar 2,2. Der Nenner 2 ergibt 1,1.

## Voraussetzungen

In jedem Schritt hat die nichtnegative ganzzahlige Matrix A die Zeilensumme q>0. Für feste nichtnegative Gewichte p gilt paarweise pᵢAᵢⱼ=pⱼAⱼᵢ.

## Grenzen

Der Beweis liefert eine ganzzahlige Ungleichung für ∏ fᵢ^(pᵢfᵢ). Für relative Entropie müssen Gesamtgewicht und Anfangsmasse positiv sein. Terme mit Gewicht null entfallen. Eine Konvergenzrate wird nicht zugesichert.

## Funktionen und Eingabereihenfolge

Argumente und Ergebnisse sind vorzeichenlos. Die Zahl gibt die Bitbreite an. Die Klammer zeigt die Reihenfolge.

flowWord → copull_markov_flow(p u8, a u8, x u8) → u32

termWord → copull_markov_term(a u8, x u8) → u16

testWord → copull_markov_balance(p u8, a u8, r u8, b u8) → u8

## Prüfumfang

Unter proof/ stehen die Lean-4.36.0-Quelle und die ausgewählten Deklarationen. Die Sätze betreffen Werte unter den angegebenen Voraussetzungen. Den Prüfumfang des C99-Abgleichs beschreibt receipts/. Die Gerätedaten sind Spaltenmaxima einzeln gelinkter Funktionen aus dem erzeugten C. Hardwarezeiten und Konvergenz zum Kontinuum sind nicht abgedeckt.

Lean 4.36.0  ·  ExchangeLaw  ·  175 Konstanten
