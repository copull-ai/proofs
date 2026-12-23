// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
// Optional Level-2 S-function. A Unit Delay outside the block holds the code.
// Scalar uint32 ports in order of previous, target, allow_rise, allow_fall.
#define S_FUNCTION_NAME rampstep
#define S_FUNCTION_LEVEL 2
#include "simstruc.h"
#include "ramp.hpp"

static void mdlInitializeSizes(SimStruct *s) {
    ssSetNumSFcnParams(s, 0);
    if (ssGetNumSFcnParams(s) != ssGetSFcnParamsCount(s)) return;
    ssSetNumContStates(s, 0);
    ssSetNumDiscStates(s, 0);
    if (!ssSetNumInputPorts(s, 4)) return;
    for (int_T index = 0; index < 4; ++index) {
        ssSetInputPortWidth(s, index, 1);
        ssSetInputPortDataType(s, index, SS_UINT32);
        ssSetInputPortDirectFeedThrough(s, index, 1);
        ssSetInputPortRequiredContiguous(s, index, 1);
    }
    if (!ssSetNumOutputPorts(s, 1)) return;
    ssSetOutputPortWidth(s, 0, 1);
    ssSetOutputPortDataType(s, 0, SS_UINT32);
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
    const auto read_port = [s](int_T index) -> uint32_t {
        return *static_cast<const uint32_T *>(ssGetInputPortSignal(s, index));
    };
    auto *output = static_cast<uint32_T *>(ssGetOutputPortSignal(s, 0));
    *output = ramp::step(read_port(0), read_port(1), read_port(2), read_port(3));
}

static void mdlTerminate(SimStruct *) {}

#ifdef MATLAB_MEX_FILE
#include "simulink.c"
#else
#include "cg_sfun.h"
#endif
