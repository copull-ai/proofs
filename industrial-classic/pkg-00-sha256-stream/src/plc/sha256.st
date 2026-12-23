(* SPDX-License-Identifier: MIT *)
(* Copyright (c) 2026 Natsuki Yamaguchi *)
(* SHA-256 on whole bytes. Each enabled scan runs at most one round.
   Set ResetIn for the first scan. When Ready was true on the last scan,
   present one Valid byte, assert Finish alone, or leave both inputs false.
   Busy scans ignore both. Done and Failed are held until reset.
   Read Digest[0] through Digest[7] as eight big-endian numerical words. *)

FUNCTION ShaAdd : DWORD
VAR_INPUT
    LeftWord, RightWord : DWORD;
END_VAR
ShaAdd := LWORD_TO_DWORD(ULINT_TO_LWORD(DWORD_TO_ULINT(LeftWord)
          + DWORD_TO_ULINT(RightWord)) AND LWORD#16#00000000FFFFFFFF);
END_FUNCTION

FUNCTION ShaConstant : DWORD
VAR_INPUT
    Position : INT;
END_VAR
CASE Position OF
    0: ShaConstant := DWORD#16#428A2F98;
    1: ShaConstant := DWORD#16#71374491;
    2: ShaConstant := DWORD#16#B5C0FBCF;
    3: ShaConstant := DWORD#16#E9B5DBA5;
    4: ShaConstant := DWORD#16#3956C25B;
    5: ShaConstant := DWORD#16#59F111F1;
    6: ShaConstant := DWORD#16#923F82A4;
    7: ShaConstant := DWORD#16#AB1C5ED5;
    8: ShaConstant := DWORD#16#D807AA98;
    9: ShaConstant := DWORD#16#12835B01;
    10: ShaConstant := DWORD#16#243185BE;
    11: ShaConstant := DWORD#16#550C7DC3;
    12: ShaConstant := DWORD#16#72BE5D74;
    13: ShaConstant := DWORD#16#80DEB1FE;
    14: ShaConstant := DWORD#16#9BDC06A7;
    15: ShaConstant := DWORD#16#C19BF174;
    16: ShaConstant := DWORD#16#E49B69C1;
    17: ShaConstant := DWORD#16#EFBE4786;
    18: ShaConstant := DWORD#16#0FC19DC6;
    19: ShaConstant := DWORD#16#240CA1CC;
    20: ShaConstant := DWORD#16#2DE92C6F;
    21: ShaConstant := DWORD#16#4A7484AA;
    22: ShaConstant := DWORD#16#5CB0A9DC;
    23: ShaConstant := DWORD#16#76F988DA;
    24: ShaConstant := DWORD#16#983E5152;
    25: ShaConstant := DWORD#16#A831C66D;
    26: ShaConstant := DWORD#16#B00327C8;
    27: ShaConstant := DWORD#16#BF597FC7;
    28: ShaConstant := DWORD#16#C6E00BF3;
    29: ShaConstant := DWORD#16#D5A79147;
    30: ShaConstant := DWORD#16#06CA6351;
    31: ShaConstant := DWORD#16#14292967;
    32: ShaConstant := DWORD#16#27B70A85;
    33: ShaConstant := DWORD#16#2E1B2138;
    34: ShaConstant := DWORD#16#4D2C6DFC;
    35: ShaConstant := DWORD#16#53380D13;
    36: ShaConstant := DWORD#16#650A7354;
    37: ShaConstant := DWORD#16#766A0ABB;
    38: ShaConstant := DWORD#16#81C2C92E;
    39: ShaConstant := DWORD#16#92722C85;
    40: ShaConstant := DWORD#16#A2BFE8A1;
    41: ShaConstant := DWORD#16#A81A664B;
    42: ShaConstant := DWORD#16#C24B8B70;
    43: ShaConstant := DWORD#16#C76C51A3;
    44: ShaConstant := DWORD#16#D192E819;
    45: ShaConstant := DWORD#16#D6990624;
    46: ShaConstant := DWORD#16#F40E3585;
    47: ShaConstant := DWORD#16#106AA070;
    48: ShaConstant := DWORD#16#19A4C116;
    49: ShaConstant := DWORD#16#1E376C08;
    50: ShaConstant := DWORD#16#2748774C;
    51: ShaConstant := DWORD#16#34B0BCB5;
    52: ShaConstant := DWORD#16#391C0CB3;
    53: ShaConstant := DWORD#16#4ED8AA4A;
    54: ShaConstant := DWORD#16#5B9CCA4F;
    55: ShaConstant := DWORD#16#682E6FF3;
    56: ShaConstant := DWORD#16#748F82EE;
    57: ShaConstant := DWORD#16#78A5636F;
    58: ShaConstant := DWORD#16#84C87814;
    59: ShaConstant := DWORD#16#8CC70208;
    60: ShaConstant := DWORD#16#90BEFFFA;
    61: ShaConstant := DWORD#16#A4506CEB;
    62: ShaConstant := DWORD#16#BEF9A3F7;
    63: ShaConstant := DWORD#16#C67178F2;
ELSE
    ShaConstant := DWORD#0;
END_CASE;
END_FUNCTION

FUNCTION_BLOCK Sha256Stream
VAR_INPUT
    ResetIn, Valid, Finish : BOOL;
    ByteIn : BYTE;
END_VAR
VAR_OUTPUT
    Ready, Done, Failed : BOOL;
    Digest : ARRAY[0..7] OF DWORD;
END_VAR
VAR
    Phase, Used, StepNo, Idx : INT;
    Ending, LastBlock, AppendByte : BOOL;
    LengthBytes : ULINT;
    BitCount : LWORD;
    Octet : BYTE;
    Words : ARRAY[0..15] OF DWORD;
    Aword, Bword, Cword, DwordVal, Eword, Fword, Gword, Hword : DWORD;
    Small0, Small1, Upper, Lower, ChooseVal, Majority, T1, T2, Expanded : DWORD;
END_VAR

IF ResetIn THEN
    Phase := 0;
    Used := 0;
    StepNo := 0;
    LengthBytes := ULINT#0;
    Ending := FALSE;
    LastBlock := FALSE;
    FOR Idx := 0 TO 15 DO Words[Idx] := DWORD#0; END_FOR;
    Digest[0] := DWORD#16#6A09E667;
    Digest[1] := DWORD#16#BB67AE85;
    Digest[2] := DWORD#16#3C6EF372;
    Digest[3] := DWORD#16#A54FF53A;
    Digest[4] := DWORD#16#510E527F;
    Digest[5] := DWORD#16#9B05688C;
    Digest[6] := DWORD#16#1F83D9AB;
    Digest[7] := DWORD#16#5BE0CD19;
ELSE
    AppendByte := FALSE;
    CASE Phase OF
    0:
        IF Valid AND (Finish OR (LengthBytes = ULINT#2305843009213693951)) THEN
            Phase := 6;
        ELSIF Valid THEN
            Octet := ByteIn;
            AppendByte := TRUE;
            LengthBytes := LengthBytes + ULINT#1;
        ELSIF Finish THEN
            Ending := TRUE;
            Octet := BYTE#16#80;
            AppendByte := TRUE;
            Phase := 1;
        END_IF;
    1:
        IF Used = 56 THEN
            FOR Idx := 0 TO 13 DO Words[Idx] := Words[Idx+2]; END_FOR;
            BitCount := SHL(ULINT_TO_LWORD(LengthBytes), 3);
            Words[14] := LWORD_TO_DWORD(SHR(BitCount, 32));
            Words[15] := LWORD_TO_DWORD(BitCount AND LWORD#16#00000000FFFFFFFF);
            LastBlock := TRUE;
            Phase := 2;
        ELSE
            Octet := BYTE#0;
            AppendByte := TRUE;
        END_IF;
    2:
        Aword := Digest[0]; Bword := Digest[1];
        Cword := Digest[2]; DwordVal := Digest[3];
        Eword := Digest[4]; Fword := Digest[5];
        Gword := Digest[6]; Hword := Digest[7];
        StepNo := 0;
        Phase := 3;
    3:
        Small0 := (SHR(Words[1], 7) OR SHL(Words[1], 25))
              XOR (SHR(Words[1], 18) OR SHL(Words[1], 14)) XOR SHR(Words[1], 3);
        Small1 := (SHR(Words[14], 17) OR SHL(Words[14], 15))
              XOR (SHR(Words[14], 19) OR SHL(Words[14], 13)) XOR SHR(Words[14], 10);
        Expanded := ShaAdd(ShaAdd(Words[0], Small0), ShaAdd(Words[9], Small1));
        Upper := (SHR(Eword, 6) OR SHL(Eword, 26))
             XOR (SHR(Eword, 11) OR SHL(Eword, 21))
             XOR (SHR(Eword, 25) OR SHL(Eword, 7));
        Lower := (SHR(Aword, 2) OR SHL(Aword, 30))
             XOR (SHR(Aword, 13) OR SHL(Aword, 19))
             XOR (SHR(Aword, 22) OR SHL(Aword, 10));
        ChooseVal := (Eword AND Fword) XOR ((NOT Eword) AND Gword);
        Majority := (Aword AND Bword) XOR (Aword AND Cword) XOR (Bword AND Cword);
        T1 := ShaAdd(ShaAdd(Hword, Upper), ShaAdd(ChooseVal, ShaAdd(ShaConstant(StepNo), Words[0])));
        T2 := ShaAdd(Lower, Majority);
        Hword := Gword; Gword := Fword; Fword := Eword; Eword := ShaAdd(DwordVal, T1);
        DwordVal := Cword; Cword := Bword; Bword := Aword; Aword := ShaAdd(T1, T2);
        FOR Idx := 0 TO 14 DO Words[Idx] := Words[Idx+1]; END_FOR;
        Words[15] := Expanded;
        IF StepNo = 63 THEN Phase := 4; ELSE StepNo := StepNo + 1; END_IF;
    4:
        Digest[0] := ShaAdd(Digest[0], Aword);
        Digest[1] := ShaAdd(Digest[1], Bword);
        Digest[2] := ShaAdd(Digest[2], Cword);
        Digest[3] := ShaAdd(Digest[3], DwordVal);
        Digest[4] := ShaAdd(Digest[4], Eword);
        Digest[5] := ShaAdd(Digest[5], Fword);
        Digest[6] := ShaAdd(Digest[6], Gword);
        Digest[7] := ShaAdd(Digest[7], Hword);
        IF LastBlock THEN Phase := 5;
        ELSIF Ending THEN Phase := 1;
        ELSE Phase := 0;
        END_IF;
    5:
        Phase := 5;
    ELSE
        Phase := 6;
    END_CASE;
    IF AppendByte THEN
        FOR Idx := 0 TO 14 DO
            Words[Idx] := SHL(Words[Idx], 8) OR SHR(Words[Idx+1], 24);
        END_FOR;
        Words[15] := SHL(Words[15], 8) OR BYTE_TO_DWORD(Octet);
        IF Used = 63 THEN
            Phase := 2;
            Used := 0;
        ELSE
            Used := Used + 1;
        END_IF;
    END_IF;
END_IF;
Ready := Phase = 0;
Done := Phase = 5;
Failed := Phase = 6;
END_FUNCTION_BLOCK
