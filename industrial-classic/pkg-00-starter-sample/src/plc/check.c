/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#include "../driver.h"
#include <stdlib.h>
#include "iec_std_lib.h"
#include "accessor.h"
#include "POUS.h"
#include "POUS.c"

TIME __CURRENT_TIME;

static uint32_t call_step(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    BOOL enabled = 0;
    const UDINT code = ___RAMPSTEP(1, &enabled, a, b, c, d);
    if (!enabled) exit(5);
    (void)___RAMPSTEP(0, &enabled, a, b, c, d);
    if (enabled) exit(6);
    return code;
}

int main(void) {
    if (sizeof(UDINT) != sizeof(uint32_t) || (UDINT)-1 != UINT32_MAX) return 7;
    return exercise(call_step);
}
