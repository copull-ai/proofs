/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b53_insert64(uint64_t identical, uint64_t edge, uint64_t shared) {
    return identical==0u && edge==0u && shared==0u;
}

uint64_t lesson_b53_level64(uint64_t exchange, uint64_t left, uint64_t right) {
    return exchange?right:left;
}

uint64_t lesson_b53_fits64(uint64_t source, uint64_t sink, uint64_t amount) {
    return amount==0u || (source>sink && source-sink>=amount);
}

uint64_t lesson_b54_cost64(uint64_t seen, uint64_t length) {
    return seen?0u:length;
}

uint64_t lesson_b54_flag64(uint64_t at_meter, uint64_t prior) {
    return at_meter!=0u || prior!=0u;
}
