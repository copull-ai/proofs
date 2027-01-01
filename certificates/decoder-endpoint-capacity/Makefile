# SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
# Copull, Natsuki Yamaguchi https://copull.ai https://github.com/copull-ai/proofs
CC ?= cc
OUT ?= build
FLAGS = -std=c99 -O3 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wundef
BARE = -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-ident -fno-pie

.PHONY: check check-files object examples limits cases
check: check-files object cases limits examples

$(OUT):
	mkdir -p "$@"

$(OUT)/screen.o: c99/decoder_endpoint_capacity_scalar.c | $(OUT)
	$(CC) $(FLAGS) $(BARE) -c "$<" -o "$@"

$(OUT)/cert: c99/decoder_endpoint_capacity_cert.c c99/retention.h $(OUT)/screen.o
	$(CC) $(FLAGS) "$<" "$(OUT)/screen.o" -o "$@"

object: $(OUT)/screen.o
	nm -u "$<" > "$(OUT)/undefined.txt"
	test ! -s "$(OUT)/undefined.txt"
	nm -g --defined-only "$<" | awk 'NF != 3 || $$2 != "T" || $$3 != "l_EndpointCapacity_screen" {bad=1} END {exit bad || NR != 1}'

cases: $(OUT)/cert
	"$<" test > "$(OUT)/test.txt"
	cmp "$(OUT)/test.txt" receipts/test.txt

limits: $(OUT)/cert
	"$<" < examples/limits.txt > "$(OUT)/limits.txt"
	cmp "$(OUT)/limits.txt" receipts/limits.txt

examples: $(OUT)/cert
	"$<" < examples/observations.txt > "$(OUT)/examples.txt"
	cmp "$(OUT)/examples.txt" receipts/examples.txt

check-files:
	sha256sum -c SHA256SUMS
