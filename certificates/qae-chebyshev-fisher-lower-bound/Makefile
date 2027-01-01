# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copull, Natsuki Yamaguchi, https://copull.ai, https://github.com/copull-ai/proofs
SHELL := /bin/sh
export LC_ALL := C
OUT ?= build
CC ?= cc
NM ?= nm
SIZE ?= size
LEAN ?= lean
SOURCE := proof/QaeChebyshevFisherLowerBound.lean
SCALAR := c99/qae_chebyshev_fisher_scalar.c
CERT := c99/qae_chebyshev_fisher_cert.c
OBJ := $(OUT)/qae_chebyshev_fisher_scalar.o
WARN := -std=c99 -Wall -Wextra -Wpedantic -pedantic-errors -Wconversion -Wsign-conversion -Wshadow -Wundef -Werror
STRICT := $(CPPFLAGS) $(CFLAGS) $(WARN)
FREE := -ffreestanding -fno-stack-protector -fno-builtin -fstack-usage
SAN ?= -O1 -g -fsanitize=undefined -fno-sanitize-recover=all
GENERATED ?= $(OUT)/Pruned.c
TAIL_FILES := examples/bounds_260.txt examples/bounds_540.txt examples/bounds_1000.txt

.PHONY: check manifest object examples risk finite negative sanitize slice lean

check: manifest object examples risk finite negative
	@echo "PASS manifest, freestanding object, examples, mean risk, finite checks, rejection controls"

manifest:
	sha256sum --strict -c SHA256SUMS

$(OUT):
	mkdir -p "$@"

$(OBJ): $(SCALAR) Makefile | $(OUT)
	$(CC) $(STRICT) -O2 $(FREE) -c "$<" -o "$@"

$(OUT)/cert: $(CERT) $(OBJ)
	$(CC) $(STRICT) -O2 "$<" "$(OBJ)" $(LDFLAGS) -o "$@"

$(OUT)/stamp_tests: c99/stamp_tests.c $(OBJ)
	$(CC) $(STRICT) -O2 "$<" "$(OBJ)" $(LDFLAGS) -o "$@"

$(OUT)/finite_checks: c99/finite_checks.c Makefile | $(OUT)
	$(CC) $(STRICT) -O2 "$<" $(LDFLAGS) -o "$@"

object: $(OBJ) $(OUT)/stamp_tests
	$(NM) -u "$(OBJ)" > "$(OUT)/undefined.txt"
	test ! -s "$(OUT)/undefined.txt"
	$(NM) -g --defined-only "$(OBJ)" > "$(OUT)/symbols.txt"
	awk '$$2 == "T" && $$3 == "l_Qae_stamp" { n++ } END { exit !(NR==1 && n==1) }' "$(OUT)/symbols.txt"
	$(SIZE) -A "$(OBJ)" > "$(OUT)/sections.txt"
	awk '$$1==".text" { t+=$$2 } $$1==".bss" || $$1==".data" { d+=$$2 } END { exit !(t>0 && d==0) }' "$(OUT)/sections.txt"
	"$(OUT)/stamp_tests" > "$(OUT)/stamp.txt"
	cmp receipts/stamp.txt "$(OUT)/stamp.txt"
	@cat "$(OUT)/symbols.txt" "$(OUT)/sections.txt" "$(OUT)/stamp.txt"

examples: $(OUT)/cert
	"$(OUT)/cert" > "$(OUT)/examples.txt"
	cmp receipts/examples.txt "$(OUT)/examples.txt"
	@cat "$(OUT)/examples.txt"

risk: $(OUT)/cert
	"$(OUT)/cert" --risk > "$(OUT)/risk.tsv"
	cmp receipts/risk.tsv "$(OUT)/risk.tsv"
	@echo "PASS 144 uniform-prior mean square risk bounds allowing bias"

finite: $(OUT)/finite_checks
	"$(OUT)/finite_checks" > "$(OUT)/finite.txt"
	cmp receipts/finite.txt "$(OUT)/finite.txt"
	@cat "$(OUT)/finite.txt"

READER ?= $(OUT)/cert
negative: $(READER) | $(OUT)
	@set -eu; \
	bad="$(OUT)/invalid.txt"; msg="$(OUT)/reason.txt"; first=examples/bounds_125.txt; count=0; \
	reject_case () { \
		rc=0; "$(READER)" "$$bad" $(TAIL_FILES) >"$(OUT)/invalid.out" 2>"$$msg" || rc=$$?; \
		if [ "$$rc" != 1 ] || [ "$$(sed 's/^.* rejected //' "$$msg")" != "$$1" ]; then \
			echo "Unexpected result at case $$count, expected rejection for $$1" >&2; cat "$$msg" >&2; exit 1; \
		fi; count=$$((count+1)); \
	}; \
	while read -r line col token reason; do \
		awk -v n="$$line" -v k="$$col" -v val="$$token" 'NR==n { $$k=sprintf("%s",val) } { print }' "$$first" >"$$bad"; \
		reject_case "$$reason"; \
	done <spec/negative.txt; \
	{ cat "$$first"; printf 'x\n'; } >"$$bad"; reject_case 'extra data'; \
	sed '$$d' "$$first" >"$$bad"; reject_case 'unexpected end'; \
	{ printf 'Q\000E'; tail -c +4 "$$first"; } >"$$bad"; reject_case 'invalid token'; \
	{ printf 'Q\302\200E'; tail -c +4 "$$first"; } >"$$bad"; reject_case 'invalid token'; \
	test "$$count" = 47; echo "PASS $$count malformed inputs with expected diagnostics"

sanitize: | $(OUT)
	$(CC) $(STRICT) $(SAN) "$(CERT)" "$(SCALAR)" $(LDFLAGS) -o "$(OUT)/cert_san"
	$(CC) $(STRICT) $(SAN) c99/stamp_tests.c "$(SCALAR)" $(LDFLAGS) -o "$(OUT)/stamp_san"
	$(CC) $(STRICT) $(SAN) c99/finite_checks.c $(LDFLAGS) -o "$(OUT)/finite_san"
	"$(OUT)/cert_san" > "$(OUT)/examples_san.txt"
	"$(OUT)/cert_san" --risk > "$(OUT)/risk_san.tsv"
	cmp receipts/risk.tsv "$(OUT)/risk_san.tsv"
	"$(OUT)/stamp_san" > "$(OUT)/stamp_san.txt"
	"$(OUT)/finite_san" > "$(OUT)/finite_san.txt"
	cmp receipts/examples.txt "$(OUT)/examples_san.txt"
	cmp receipts/stamp.txt "$(OUT)/stamp_san.txt"
	cmp receipts/finite.txt "$(OUT)/finite_san.txt"
	$(MAKE) negative OUT="$(OUT)/san_rejections" READER="$(abspath $(OUT)/cert_san)"

slice: | $(OUT)
	@echo "748b07e8ea51cfa3ac3afadf91a1425888a0f83d97069ecc8bb9ca105a24d723  $(GENERATED)" | sha256sum --strict -c -
	dd if="$(GENERATED)" of="$(OUT)/generated.body" bs=1 skip=24257 count=4553 status=none
	dd if="$(SCALAR)" of="$(OUT)/standalone.body" bs=1 skip=826 count=4553 status=none
	cmp "$(OUT)/generated.body" "$(OUT)/standalone.body"
	@echo "85769e493d7d495ddae2b66c1e2e34ea75ef3b9fb03a7b605fe50c1dc053d5b1  $(OUT)/standalone.body" | sha256sum --strict -c -

# Optional local reproduction only. The original verification receipts are immutable.
lean: manifest | $(OUT)
	$(LEAN) --version | grep -E 'version 4[.]36[.]0([ ,]|$$)'
	cp "$(SOURCE)" "$(OUT)/Pruned.lean"
	cd "$(OUT)" && $(LEAN) -j1 -D Elab.async=false -o Pruned.olean -c Pruned.c Pruned.lean
	$(MAKE) slice OUT="$(OUT)" GENERATED="$(OUT)/Pruned.c"

.PHONY: tokens cortex-m4

# Increment decimal strings one character at a time, including values above 2^64.
tokens: $(OUT)/cert
	@set -eu; \
	set -- examples/bounds_125.txt $(TAIL_FILES); \
	"$(OUT)/cert" "$$@" >"$(OUT)/baseline.txt"; cmp receipts/examples.txt "$(OUT)/baseline.txt"; \
	idx=0; total=0; bad="$(OUT)/changed.txt"; msg="$(OUT)/changed.log"; \
	for file in "$$@"; do \
		idx=$$((idx+1)); n=$$(wc -w <"$$file"); i=0; \
		while [ "$$i" -lt "$$n" ]; do \
			i=$$((i+1)); \
			awk -v t="$$i" 'function inc(x, k,y,d) { \
				if (x !~ /^[0-9]+$$/) return x "X"; \
				for (k=length(x); k>0; k--) { d=substr(x,k,1); \
					if (d!="9") return substr(x,1,k-1) (d+1) y; y="0" y } \
				return "1" y } \
				{ if (t>0 && t<=NF) $$t=inc($$t); t-=NF; print }' "$$file" >"$$bad"; \
			rc=0; case "$$idx" in \
				1) "$(OUT)/cert" "$$bad" "$$2" "$$3" "$$4" ;; \
				2) "$(OUT)/cert" "$$1" "$$bad" "$$3" "$$4" ;; \
				3) "$(OUT)/cert" "$$1" "$$2" "$$bad" "$$4" ;; \
				4) "$(OUT)/cert" "$$1" "$$2" "$$3" "$$bad" ;; \
			esac >"$(OUT)/changed.out" 2>"$$msg" || rc=$$?; \
			if [ "$$rc" != 1 ] || ! grep -Eq ' token [0-9]+ rejected .+' "$$msg"; then \
				echo "Unexpected result for $$file at token $$i" >&2; cat "$$msg" >&2; exit 1; \
			fi; \
		done; \
		echo "PASS $$file, $$n single-token rejections"; total=$$((total+n)); \
	done; test "$$total" = 6916

CROSS ?= arm-none-eabi-
cortex-m4: | $(OUT)
	$(CROSS)gcc $(STRICT) $(FREE) -mthumb -march=armv7e-m -mtune=cortex-m4 -Os -c "$(SCALAR)" -o "$(OUT)/stamp-m4.o"
	$(CROSS)nm -u "$(OUT)/stamp-m4.o" >"$(OUT)/undefined-m4.txt"
	test ! -s "$(OUT)/undefined-m4.txt"
	$(CROSS)nm -g --defined-only "$(OUT)/stamp-m4.o"
	$(CROSS)size -A "$(OUT)/stamp-m4.o"
