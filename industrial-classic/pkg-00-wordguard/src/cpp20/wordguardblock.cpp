// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
// Optional Level-2 C++ S-function. Build with the host's Simulink headers.
// Four scalar uint32 inputs a,b,x,y feed mask, selected and zero outputs.
// The zero is an output value. It does not clear an upstream signal buffer.
#define S_FUNCTION_NAME wordguardblock
#define S_FUNCTION_LEVEL 2
#include "simstruc.h"
#include "wordguard.hpp"

static void mdlInitializeSizes(SimStruct *s) {
    ssSetNumSFcnParams(s, 0);
    if (ssGetNumSFcnParams(s) != ssGetSFcnParamsCount(s)) return;
    ssSetNumContStates(s, 0);
    ssSetNumDiscStates(s, 0);
    if (!ssSetNumInputPorts(s, 4)) return;
    for (int_T k = 0; k < 4; ++k) {
        ssSetInputPortWidth(s, k, 1);
        ssSetInputPortDataType(s, k, SS_UINT32);
        ssSetInputPortRequiredContiguous(s, k, 1);
        ssSetInputPortDirectFeedThrough(s, k, 1);
    }
    if (!ssSetNumOutputPorts(s, 3)) return;
    for (int_T k = 0; k < 3; ++k) {
        ssSetOutputPortWidth(s, k, 1);
        ssSetOutputPortDataType(s, k, SS_UINT32);
    }
    ssSetNumSampleTimes(s, 1);
    ssSetNumRWork(s, 0);
    ssSetNumIWork(s, 0);
    ssSetNumPWork(s, 0);
    ssSetNumModes(s, 0);
    ssSetNumNonsampledZCs(s, 0);
    ssSetOptions(s, SS_OPTION_EXCEPTION_FREE_CODE);
}

static void mdlInitializeSampleTimes(SimStruct *s) {
    ssSetSampleTime(s, 0, INHERITED_SAMPLE_TIME);
    ssSetOffsetTime(s, 0, 0.0);
}

static void mdlOutputs(SimStruct *s, int_T) {
    const auto input = [s](int_T k) {
        return *static_cast<const uint32_T *>(ssGetInputPortSignal(s, k));
    };
    const uint32_t a = input(0), b = input(1), x = input(2), y = input(3);
    *static_cast<uint32_T *>(ssGetOutputPortSignal(s, 0)) = wordguard::equal_mask(a, b);
    *static_cast<uint32_T *>(ssGetOutputPortSignal(s, 1)) = wordguard::choose(a, b, x, y);
    *static_cast<uint32_T *>(ssGetOutputPortSignal(s, 2)) = wordguard::erase_word(x);
}

static void mdlTerminate(SimStruct *) {}

#ifdef MATLAB_MEX_FILE
#include "simulink.c"
#else
#include "cg_sfun.h"
#endif
