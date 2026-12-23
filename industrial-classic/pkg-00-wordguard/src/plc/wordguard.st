(* SPDX-License-Identifier: MIT *)
(* Copyright (c) 2026 Natsuki Yamaguchi *)
(* Evaluate one pair per enabled call. Use WGNextWord with ClearEn
   to request a zero value for an external destination. *)

FUNCTION WGEqualMask : DWORD
VAR_INPUT
    Aword : DWORD;
    Bword : DWORD;
END_VAR
WGEqualMask := SEL(Aword = Bword, DWORD#16#00000000, DWORD#16#FFFFFFFF);
END_FUNCTION

FUNCTION WGChoose : DWORD
VAR_INPUT
    Aword : DWORD;
    Bword : DWORD;
    Xword : DWORD;
    Yword : DWORD;
END_VAR
WGChoose := Yword XOR ((Xword XOR Yword) AND WGEqualMask(Aword, Bword));
END_FUNCTION

FUNCTION WGEraseWord : DWORD
VAR_INPUT
    Xword : DWORD;
END_VAR
WGEraseWord := DWORD#16#00000000;
END_FUNCTION

FUNCTION WGNextWord : DWORD
VAR_INPUT
    Aword : DWORD;
    Bword : DWORD;
    Xword : DWORD;
    Yword : DWORD;
    ClearEn : BOOL;
END_VAR
VAR
    Picked : DWORD;
END_VAR
Picked := WGChoose(Aword, Bword, Xword, Yword);
WGNextWord := SEL(ClearEn, Picked, WGEraseWord(Picked));
END_FUNCTION
