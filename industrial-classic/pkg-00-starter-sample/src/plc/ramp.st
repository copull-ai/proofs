(* SPDX-License-Identifier: MIT *)
(* Copyright (c) 2026 Natsuki Yamaguchi *)
(* Call once per update. Store the result in a UDINT for the next scan. *)
FUNCTION RampStep : UDINT
VAR_INPUT
    PreviousCode : UDINT;
    TargetCode : UDINT;
    AllowRise : UDINT;
    AllowFall : UDINT;
END_VAR
IF (PreviousCode < TargetCode) AND (AllowRise <> UDINT#0) THEN
    RampStep := PreviousCode + UDINT#1;
ELSIF (TargetCode < PreviousCode) AND (AllowFall <> UDINT#0) THEN
    RampStep := PreviousCode - UDINT#1;
ELSE
    RampStep := PreviousCode;
END_IF;
END_FUNCTION
