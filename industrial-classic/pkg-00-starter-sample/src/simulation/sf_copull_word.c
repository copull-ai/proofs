/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer bus, one input port and one output port. Simulation only.
 * Tag, reset, state and all validity inputs are supplied by the caller.
 * Nondelayed direct feedthrough. Insert an explicit state delay for feedback. */
#include <stdint.h>
#include "../c99/word.h"

/* Direct integer bus interface, also used by the simulator callback. */
uint32_t sf_copull_word_output(const uint32_t in[4]) {
    return copull_word(in[0], in[1], in[2], in[3]);
}

#ifdef MATLAB_MEX_FILE
#define S_FUNCTION_NAME sf_copull_word
#define S_FUNCTION_LEVEL 2
#include "simstruc.h"

static void mdlInitializeSizes(SimStruct *S) {
    ssSetNumSFcnParams(S,0);
    if (ssGetNumSFcnParams(S)!=ssGetSFcnParamsCount(S)) return;
    ssSetNumContStates(S,0);
    ssSetNumDiscStates(S,0);
    if (!ssSetNumInputPorts(S,1)) return;
    ssSetInputPortWidth(S,0,4);
    ssSetInputPortDataType(S,0,SS_UINT32);
    ssSetInputPortRequiredContiguous(S,0,1);
    ssSetInputPortDirectFeedThrough(S,0,1);
    if (!ssSetNumOutputPorts(S,1)) return;
    ssSetOutputPortWidth(S,0,1);
    ssSetOutputPortDataType(S,0,SS_UINT32);
    ssSetNumSampleTimes(S,1);
    ssSetNumPWork(S,0);
    ssSetNumRWork(S,0);
    ssSetNumIWork(S,0);
    ssSetNumModes(S,0);
    ssSetNumNonsampledZCs(S,0);
    ssSetOptions(S,0);
}

static void mdlInitializeSampleTimes(SimStruct *S) {
    ssSetSampleTime(S,0,INHERITED_SAMPLE_TIME);
    ssSetOffsetTime(S,0,0.0);
}

static void mdlOutputs(SimStruct *S,int_T tid) {
    const uint32_T *in=(const uint32_T *)ssGetInputPortSignal(S,0);
    uint32_T *out=(uint32_T *)ssGetOutputPortSignal(S,0);
    unsigned j;
    (void)tid;
    uint32_t u[4],v[1];
    for (j=0; j<4u; j++) u[j]=(uint32_t)in[j];
    v[0]=sf_copull_word_output(u);
    for (j=0; j<1u; j++) out[j]=(uint32_T)v[j];
}
static void mdlTerminate(SimStruct *S) { (void)S; }

#include "simulink.c"
#endif
