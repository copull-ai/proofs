/* SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull, https://copull.ai, https://github.com/copull-ai/proofs
 * Signal functions from lmtlssss/benchmarks PR 103, generated for verification.
 */
static inline uint64_t cell0(uint64_t a, uint64_t b)
{
    return (b & ~a);
}
static inline uint64_t cell1(uint64_t a, uint64_t b, uint64_t c)
{
    return (c & (a ^ b));
}
static inline uint64_t cell2(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((b & d) ^ (c & (d | ~a)));
}
static inline uint64_t cell3(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((a & (b ^ (d & e))) ^ (c & (d ^ e)));
}
static inline uint64_t cell4(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & c) ^ (f & (d | ~a))) ^ (e & (d ^ (b & ((a & d) ^ (f & (a ^ d)))))));
}
static inline uint64_t cell5(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~b | (d ^ ~f)) ^ (c & (d & (f | (a & b))))) ^ (e & (c ^ (a & ((b & (f & (c | d))) | (~b & (f | (c & d))))))));
}
static inline uint64_t cell6(uint64_t a, uint64_t b, uint64_t c)
{
    return (~c ^ (a & b));
}
static inline uint64_t cell7(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((d & (~b ^ (e & (b | (a & f))))) ^ (c & (e ^ (f & ((b & (a | (d | e))) | (~b & (d & (a ^ e))))))));
}
static inline uint64_t cell8(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell9(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((d ^ ~e) ^ (b & (c & ~a)));
}
static inline uint64_t cell10(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~d | (e ^ ~f)) ^ (b & (e & (f | (c & d))))) ^ (a & (c & (f & (~d & (b ^ e))))));
}
static inline uint64_t cell11(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell12(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((c ^ ~d) ^ (a & b));
}
static inline uint64_t cell13(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((d ^ (b | c)) ^ (a & (b ^ c)));
}
static inline uint64_t cell14(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((a | b) ^ (c & (d & (a ^ b))));
}
static inline uint64_t cell15(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (c & (~d ^ (e & (d | (a & b)))));
}
static inline uint64_t cell16(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (b & (c & (a | f))))));
}
static inline uint64_t cell17(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((e ^ f) ^ (a & b)) ^ (c & d));
}
static inline uint64_t cell18(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((b ^ c) ^ (~a & ((d | ~e) ^ (f & (d ^ ~e)))));
}
static inline uint64_t cell19(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d | (a & (b & c))));
}
static inline uint64_t cell20(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell21(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell22(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b | ~a) ^ (c & (d & (a ^ ~b)))) ^ (e & (f & (a ^ ~b))));
}
static inline uint64_t cell23(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((c ^ (d ^ (e ^ f))) ^ (a & b));
}
static inline uint64_t cell24(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((c ^ (a & (d | e))) ^ (b & (a ^ (d | e))));
}
static inline uint64_t cell25(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((b & ~c) ^ (e & (b ^ c))) ^ (f & (b ^ (c ^ e)))) ^ (d & (~a | (b ^ (c ^ (e ^ f))))));
}
static inline uint64_t cell26(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell27(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (b & (c & (a | f))))));
}
static inline uint64_t cell28(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((e ^ ~f) ^ (a & b)) ^ (c & d));
}
static inline uint64_t cell29(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((b ^ c) ^ (~a & ((~d | ~e) ^ (f & (d ^ e)))));
}
static inline uint64_t cell30(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell31(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell32(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a & ((d & (e & (f & ~b))) ^ (~c & ((d & (e & f)) ^ (~b & ((d & e) ^ (f & (d ^ e)))))))) | (~a & (d | (e | (f | ~c)))));
}
static inline uint64_t cell33(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell34(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a | b) ^ (c & (d & (a ^ b)))) ^ (e & (f & (a ^ b))));
}
static inline uint64_t cell35(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell36(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((c ^ (a & (d | e))) ^ (b & (a ^ (d | e))));
}
static inline uint64_t cell37(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell38(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell39(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell40(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell41(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (c ^ (d ^ (a | ~b)));
}
static inline uint64_t cell42(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((b ^ c) ^ (~a & ((~d | ~e) ^ (f & (d ^ e)))));
}
static inline uint64_t cell43(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((a | b) ^ (d & (~c & (a ^ b))));
}
static inline uint64_t cell44(uint64_t a, uint64_t b, uint64_t c)
{
    return (c & (a ^ b));
}
static inline uint64_t cell45(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell46(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell47(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell48(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell49(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell50(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((c ^ ~d) ^ (a & (e | f))) ^ (b & (a ^ (e | f))));
}
static inline uint64_t cell51(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((a | ~c) ^ (d & (b ^ (a & c))));
}
static inline uint64_t cell52(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell53(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell54(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell55(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell56(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell57(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell58(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell59(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~a | (~b ^ (d & e))) ^ (c & (d ^ e)));
}
static inline uint64_t cell60(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell61(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell62(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (f & (((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))))) ^ (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))) ^ (f & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell63(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell64(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell65(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell66(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a | ~f) ^ (d & (e ^ (a & f)))) ^ (b & (c ^ (e & ((a & d) ^ (f & (a ^ d)))))));
}
static inline uint64_t cell67(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell68(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell69(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell70(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell71(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell72(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell73(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell74(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~b | (d ^ ~f)) ^ (c & (d & (f | (a & b))))) ^ (e & (c ^ (a & ((b & (f & (c | d))) | (~b & (f | (c & d))))))));
}
static inline uint64_t cell75(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell76(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell77(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell78(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell79(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell80(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell81(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell82(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (b & (a ^ ~c))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell83(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((d & (~b ^ (e & (b | (a & f))))) ^ (c & (e ^ (f & ((b & (a | (d | e))) | (~b & (d & (a ^ e))))))));
}
static inline uint64_t cell84(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell85(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell86(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell87(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell88(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell89(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell90(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~d | (e ^ ~f)) ^ (b & (e & (f | (c & d))))) ^ (a & (c & (f & (~d & (b ^ e))))));
}
static inline uint64_t cell91(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell92(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell93(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell94(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell95(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell96(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c | (d | (e | f)))) | (~a & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e))))))) ^ (b & ((((a & c) ^ (d & (a | c))) ^ (e & ((a | c) ^ (d & (a ^ ~c))))) ^ (f & (((a | c) ^ (d & (a ^ ~c))) ^ (e & (a ^ (c ^ ~d))))))));
}
static inline uint64_t cell97(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell98(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell99(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (~b & ~c)) ^ (a & (b ^ c)));
}
static inline uint64_t cell100(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (b & (a ^ ~c))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell101(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (f & (((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))))) ^ (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))) ^ (f & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell102(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (c & (~d ^ (e & (d | (a & b)))));
}
static inline uint64_t cell103(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell104(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell105(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell106(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell107(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell108(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell109(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell110(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell111(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell112(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c | (d | (e | f)))) | (~a & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e))))))) ^ (b & ((((a & c) ^ (d & (a | c))) ^ (e & ((a | c) ^ (d & (a ^ ~c))))) ^ (f & (((a | c) ^ (d & (a ^ ~c))) ^ (e & (a ^ (c ^ ~d))))))));
}
static inline uint64_t cell113(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell114(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell115(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell116(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell117(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell118(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d | (a & (b & c))));
}
static inline uint64_t cell119(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (~e & (b ^ (c ^ ~d)))) ^ (a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell120(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell121(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell122(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell123(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (~b & ~c)) ^ (a & (b ^ c)));
}
static inline uint64_t cell124(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell125(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (~a & ((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))))) ^ (~f & ((((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell126(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell127(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell128(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell129(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell130(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell131(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell132(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (b & (a ^ ~c))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell133(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell134(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell135(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell136(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell137(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (e & (a ^ (b ^ c)))) ^ (~d & (a ^ (b ^ (c ^ e)))));
}
static inline uint64_t cell138(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell139(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell140(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell141(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell142(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c | (d | (e | f)))) | (~a & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e))))))) ^ (b & ((((a & c) ^ (d & (a | c))) ^ (e & ((a | c) ^ (d & (a ^ ~c))))) ^ (f & (((a | c) ^ (d & (a ^ ~c))) ^ (e & (a ^ (c ^ ~d))))))));
}
static inline uint64_t cell143(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell144(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell145(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell146(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell147(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (~f & (a ^ (b ^ (c ^ (d ^ ~e))))));
}
static inline uint64_t cell148(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell149(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell150(uint64_t a, uint64_t b)
{
    return (b & ~a);
}
static inline uint64_t cell151(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell152(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell153(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (f & (((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))))) ^ (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))) ^ (f & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell154(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell155(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell156(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c & (d & e))) ^ (f & (((a & c) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (~b & (((a & (c & d)) ^ (e & ((a & c) ^ (d & (a ^ c))))) ^ (f & (a ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell157(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell158(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell159(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell160(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell161(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell162(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a & ((b & (c | (d | (e | f)))) | (~b & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e)))))))) | (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b | c))))) ^ (f & (((b & c) ^ (d & (b | c))) ^ (e & ((b | c) ^ (d & (b ^ ~c)))))))));
}
static inline uint64_t cell163(uint64_t a, uint64_t b, uint64_t c)
{
    return (c & (a ^ b));
}
static inline uint64_t cell164(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell165(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell166(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & c)) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))) ^ (~b & (a ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell167(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell168(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell169(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell170(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell171(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell172(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (~b & ~c)) ^ (a & (b ^ c)));
}
static inline uint64_t cell173(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell174(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell175(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell176(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell177(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c & (d & e))) ^ (f & (((a & c) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (~b & (((a & (c & d)) ^ (e & ((a & c) ^ (d & (a ^ c))))) ^ (f & (a ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell178(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell179(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell180(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell181(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((a | ~c) ^ (d & (b ^ (a & c))));
}
static inline uint64_t cell182(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell183(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell184(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell185(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell186(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell187(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell188(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell189(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell190(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell191(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell192(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell193(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~a | (~b ^ (d & e))) ^ (c & (d ^ e)));
}
static inline uint64_t cell194(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell195(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (f & (((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))))) ^ (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))) ^ (f & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell196(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell197(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell198(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell199(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell200(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell201(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a | ~f) ^ (d & (e ^ (a & f)))) ^ (b & (c ^ (e & ((a & d) ^ (f & (a ^ d)))))));
}
static inline uint64_t cell202(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell203(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell204(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell205(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell206(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell207(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell208(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell209(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell210(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell211(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell212(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell213(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell214(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell215(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell216(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell217(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell218(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell219(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell220(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell221(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~b | (d ^ ~f)) ^ (c & (d & (f | (a & b))))) ^ (e & (c ^ (a & ((b & (f & (c | d))) | (~b & (f | (c & d))))))));
}
static inline uint64_t cell222(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell223(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell224(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell225(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell226(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell227(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell228(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell229(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell230(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & ~b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell231(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((d & (~b ^ (e & (b | (a & f))))) ^ (c & (e ^ (f & ((b & (a | (d | e))) | (~b & (d & (a ^ e))))))));
}
static inline uint64_t cell232(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell233(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell234(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell235(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell236(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell237(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell238(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell239(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell240(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell241(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell242(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell243(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (b & (a ^ ~c))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell244(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~d | (e ^ ~f)) ^ (b & (e & (f | (c & d))))) ^ (a & (c & (f & (~d & (b ^ e))))));
}
static inline uint64_t cell245(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell246(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell247(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell248(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell249(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell250(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell251(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (~f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell252(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & ~b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell253(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell254(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell255(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (d & (c ^ (a & ((b & (c | (e | f))) | (~b & (c & (e & f)))))));
}
static inline uint64_t cell256(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell257(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell258(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (d & (a ^ b))) ^ (e & (a ^ (b ^ d)))) ^ (~c & (a ^ (b ^ (d ^ e))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell259(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c | (d | (e | f)))) | (~a & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e))))))) ^ (b & ((((a & c) ^ (d & (a | c))) ^ (e & ((a | c) ^ (d & (a ^ ~c))))) ^ (f & (((a | c) ^ (d & (a ^ ~c))) ^ (e & (a ^ (c ^ ~d))))))));
}
static inline uint64_t cell260(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ ~b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell261(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (c & (~d ^ (e & (d | (a & b)))));
}
static inline uint64_t cell262(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell263(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell264(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell265(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell266(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell267(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell268(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (~f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell269(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell270(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell271(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell272(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((e ^ ~f) ^ (b & (c & (d & ~a))));
}
static inline uint64_t cell273(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((d ^ (e ^ (b | c))) ^ (a & (b ^ c)));
}
static inline uint64_t cell274(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a | b) ^ (d & (e & (f & (~c & (a ^ b))))));
}
static inline uint64_t cell275(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d | (a & (b & c))));
}
static inline uint64_t cell276(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (~e & (b ^ (c ^ ~d)))) ^ (a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell277(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((e & ((a & (b | (c | d))) | (~a & ((b & c) ^ (d & (b ^ c)))))) | (~e & (a | (b | (c | d))))) ^ (f & ((((a ^ b) ^ (e & (a | b))) ^ (c & ((a | ~e) ^ (b & (a ^ e))))) ^ (d & (((a | ~e) ^ (b & (a ^ e))) ^ (c & (a ^ (b ^ e))))))));
}
static inline uint64_t cell278(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell279(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & ~b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell280(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell281(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell282(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell283(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell284(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell285(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b | (c | (d | e)))) | (~a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d))))))) ^ (f & ((((a & b) ^ (c & (a | b))) ^ (d & ((a | b) ^ (c & (a ^ ~b))))) ^ (e & (((a | b) ^ (c & (a ^ ~b))) ^ (d & (a ^ (b ^ ~c))))))));
}
static inline uint64_t cell286(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell287(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell288(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell289(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell290(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell291(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (~b & ~c)) ^ (a & (b ^ c)));
}
static inline uint64_t cell292(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a & b) ^ (c & (a ^ b)));
}
static inline uint64_t cell293(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b | e)) ^ (a & (b ^ e))) ^ (c & (a ^ (b ^ e)))) ^ (d & (a ^ (b ^ (c ^ e)))));
}
static inline uint64_t cell294(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (b & (a ^ ~c))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell295(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell296(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell297(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell298(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell299(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell300(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell301(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (~f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell302(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell303(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell304(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (~a & ((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))))) ^ (~f & ((((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell305(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell306(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((e ^ ~f) ^ (b & (c & (d & ~a))));
}
static inline uint64_t cell307(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell308(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a | b) ^ (d & (e & (f & (~c & (a ^ b))))));
}
static inline uint64_t cell309(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell310(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell311(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell312(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell313(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell314(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c | (d | (e | f)))) | (~a & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e))))))) ^ (b & ((((a & c) ^ (d & (a | c))) ^ (e & ((a | c) ^ (d & (a ^ ~c))))) ^ (f & (((a | c) ^ (d & (a ^ ~c))) ^ (e & (a ^ (c ^ ~d))))))));
}
static inline uint64_t cell315(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (~f & (a ^ (b ^ (c ^ (d ^ ~e))))));
}
static inline uint64_t cell316(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell317(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell318(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a | (d | (e | ~b))) ^ (f & (((a | ~b) ^ (d & (a ^ b))) ^ (e & (a ^ (b ^ d)))))) ^ (c & (((a & (d & e)) ^ (~b & ((a & d) ^ (e & (a ^ d))))) ^ (~f & (a ^ (b ^ (d ^ ~e)))))));
}
static inline uint64_t cell319(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell320(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell321(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell322(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell323(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell324(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (d & (a ^ b))) ^ (e & (a ^ (b ^ d)))) ^ (~c & (a ^ (b ^ (d ^ e)))));
}
static inline uint64_t cell325(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ ~e))))));
}
static inline uint64_t cell326(uint64_t a, uint64_t b)
{
    return (b & ~a);
}
static inline uint64_t cell327(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell328(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell329(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell330(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell331(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a & ((b & (c | (d | (e | f)))) | (~b & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e)))))))) | (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b | c))))) ^ (f & (((b & c) ^ (d & (b | c))) ^ (e & ((b | c) ^ (d & (b ^ ~c)))))))));
}
static inline uint64_t cell332(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell333(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell334(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (b & (c & (d & ~a)));
}
static inline uint64_t cell335(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (f & (((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))))) ^ (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))) ^ (f & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell336(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell337(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell338(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell339(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | ~b)) ^ (d & (a ^ b))) ^ (~c & (a ^ (b ^ d)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell340(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b | (c | (d | e)))) | (~a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d))))))) ^ (f & ((((a & b) ^ (c & (a | b))) ^ (d & ((a | b) ^ (c & (a ^ ~b))))) ^ (e & (((a | b) ^ (c & (a ^ ~b))) ^ (d & (a ^ (b ^ ~c))))))));
}
static inline uint64_t cell341(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & ~b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell342(uint64_t a, uint64_t b, uint64_t c)
{
    return (c & (a ^ b));
}
static inline uint64_t cell343(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell344(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell345(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell346(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell347(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell348(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell349(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c & (d & e))) ^ (f & (((a & c) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (~b & (((a & (c & d)) ^ (e & ((a & c) ^ (d & (a ^ c))))) ^ (f & (a ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell350(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell351(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell352(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell353(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | c)) ^ (b & (a ^ c))) ^ (~d & (a ^ (b ^ ~c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell354(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((f & ((c & d) ^ (e & (c ^ d)))) ^ (~a & ((c & (d & e)) ^ (f & (c ^ (d ^ e)))))) ^ (~b & (((c & (d & e)) ^ (f & (c ^ (d ^ e)))) ^ (~a & ((f ^ (c & d)) ^ (e & (c ^ d)))))));
}
static inline uint64_t cell355(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell356(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell357(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell358(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (~f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell359(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell360(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((a | ~c) ^ (d & (b ^ (a & c))));
}
static inline uint64_t cell361(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (b & c)) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e)))));
}
static inline uint64_t cell362(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell363(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((e ^ ~f) ^ (b & (c & (d & ~a))));
}
static inline uint64_t cell364(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell365(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a | b) ^ (d & (e & (f & (~c & (a ^ b))))));
}
static inline uint64_t cell366(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & (c & (d & e))) ^ (f & (((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))))) ^ (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b ^ c))))) ^ (f & (b ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell367(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~a | (~b ^ (d & e))) ^ (c & (d ^ e)));
}
static inline uint64_t cell368(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell369(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell370(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell371(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell372(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell373(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell374(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (~f & (a ^ (b ^ (c ^ (d ^ ~e))))));
}
static inline uint64_t cell375(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((f & ((a & d) ^ (e & (a ^ d)))) ^ (~b & ((a & (d & e)) ^ (f & (a ^ (d ^ e)))))) ^ (~c & (((a & (d & e)) ^ (f & (a ^ (d ^ e)))) ^ (~b & ((f ^ (a & d)) ^ (e & (a ^ d)))))));
}
static inline uint64_t cell376(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell377(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell378(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell379(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | b)) ^ (c & (a ^ b))) ^ (~d & (a ^ (b ^ ~c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell380(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell381(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell382(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell383(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a | ~f) ^ (d & (e ^ (a & f)))) ^ (b & (c ^ (e & ((a & d) ^ (f & (a ^ d)))))));
}
static inline uint64_t cell384(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell385(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a & ((b & (c | (d | (e | f)))) | (~b & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e)))))))) | (~a & (((b & (c & d)) ^ (e & ((b & c) ^ (d & (b | c))))) ^ (f & (((b & c) ^ (d & (b | c))) ^ (e & ((b | c) ^ (d & (b ^ ~c)))))))));
}
static inline uint64_t cell386(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell387(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell388(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell389(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((f & ((a & d) ^ (e & (a ^ d)))) ^ (~b & ((a & (d & e)) ^ (f & (a ^ (d ^ e)))))) ^ (~c & (((a & (d & e)) ^ (f & (a ^ (d ^ e)))) ^ (~b & ((f ^ (a & d)) ^ (e & (a ^ d)))))));
}
static inline uint64_t cell390(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell391(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~b | (d ^ ~f)) ^ (c & (d & (f | (a & b))))) ^ (e & (c ^ (a & ((b & (f & (c | d))) | (~b & (f | (c & d))))))));
}
static inline uint64_t cell392(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell393(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell394(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell395(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell396(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b & (c & d))) ^ (e & ((a & (b & c)) ^ (d & ((a & b) ^ (c & (a ^ b))))))) ^ (f & ((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))))));
}
static inline uint64_t cell397(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell398(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ ~e))))));
}
static inline uint64_t cell399(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ c));
}
static inline uint64_t cell400(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell401(uint64_t a, uint64_t b, uint64_t c)
{
    return ((c | ~a) ^ (b & (a ^ ~c)));
}
static inline uint64_t cell402(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (b | (c | (d | e)))) | (~a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d))))))) ^ (f & ((((a & b) ^ (c & (a | b))) ^ (d & ((a | b) ^ (c & (a ^ ~b))))) ^ (e & (((a | b) ^ (c & (a ^ ~b))) ^ (d & (a ^ (b ^ ~c))))))));
}
static inline uint64_t cell403(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((d & (~b ^ (e & (b | (a & f))))) ^ (c & (e ^ (f & ((b & (a | (d | e))) | (~b & (d & (a ^ e))))))));
}
static inline uint64_t cell404(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell405(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell406(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell407(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell408(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (b & (a ^ ~c))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell409(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell410(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((e ^ ~f) ^ (b & (c & (d & ~a))));
}
static inline uint64_t cell411(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell412(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((a | b) ^ (d & (e & (f & (~c & (a ^ b))))));
}
static inline uint64_t cell413(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~d | (e ^ ~f)) ^ (b & (e & (f | (c & d))))) ^ (a & (c & (f & (~d & (b ^ e))))));
}
static inline uint64_t cell414(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell415(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell416(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell417(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell418(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell419(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell420(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c | (d | (e | f)))) | (~a & ((c & (d | (e | f))) | (~c & ((d & e) ^ (f & (d ^ e))))))) ^ (b & ((((a & c) ^ (d & (a | c))) ^ (e & ((a | c) ^ (d & (a ^ ~c))))) ^ (f & (((a | c) ^ (d & (a ^ ~c))) ^ (e & (a ^ (c ^ ~d))))))));
}
static inline uint64_t cell421(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell422(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ ~c));
}
static inline uint64_t cell423(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell424(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a | c) ^ (b & (a ^ c)));
}
static inline uint64_t cell425(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (d & (a ^ b))) ^ (e & (a ^ (b ^ d)))) ^ (~c & (a ^ (b ^ (d ^ e))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell426(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (c & (~d ^ (e & (d | (a & b)))));
}
static inline uint64_t cell427(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell428(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell429(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell430(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell431(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell432(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell433(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell434(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ ~c));
}
static inline uint64_t cell435(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell436(uint64_t a, uint64_t b, uint64_t c)
{
    return ((b | c) ^ (a & (b ^ c)));
}
static inline uint64_t cell437(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((e & ((a & (b | (c | d))) | (~a & ((b & c) ^ (d & (b ^ c)))))) | (~e & (a | (b | (c | d))))) ^ (f & ((((a ^ b) ^ (e & (a | b))) ^ (c & ((a | ~e) ^ (b & (a ^ e))))) ^ (d & (((a | ~e) ^ (b & (a ^ e))) ^ (c & (a ^ (b ^ e))))))));
}
static inline uint64_t cell438(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d | (a & (b & c))));
}
static inline uint64_t cell439(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell440(uint64_t a, uint64_t b)
{
    return (a & b);
}
static inline uint64_t cell441(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell442(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell443(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell444(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ f)))));
}
static inline uint64_t cell445(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell446(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ ~c));
}
static inline uint64_t cell447(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell448(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a | c) ^ (b & (a ^ c)));
}
static inline uint64_t cell449(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (~f & (a ^ ~c))) ^ (b & (a ^ (c ^ f)))) ^ (d & (a ^ (b ^ (c ^ f))))) ^ (e & (a ^ (b ^ (c ^ (d ^ f))))));
}
static inline uint64_t cell450(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell451(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell452(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell453(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell454(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell455(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell456(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell457(uint64_t a, uint64_t b, uint64_t c)
{
    return (a ^ (b ^ ~c));
}
static inline uint64_t cell458(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell459(uint64_t a, uint64_t b, uint64_t c)
{
    return ((b | c) ^ (a & (b ^ c)));
}
static inline uint64_t cell460(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~d | (~e | (a & b))) ^ (c & b));
}
static inline uint64_t cell461(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell462(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell463(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell464(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b | (c | (~a | ~e))) ^ (f & (((a ^ e) ^ (b & (a | e))) ^ (c & ((a | e) ^ (b & (a ^ e))))))) ^ (~d & (((a & (e & f)) ^ (~b & ((a & e) ^ (f & (a ^ e))))) ^ (~c & (((a & e) ^ (f & (a ^ e))) ^ (~b & (a ^ (e ^ f))))))));
}
static inline uint64_t cell465(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((b & c) ^ (d & (b ^ c))) ^ (e & (b ^ (c ^ d)))) ^ (~a & (b ^ (c ^ (d ^ e))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell466(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell467(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ ~e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell468(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & b) ^ (c & (a ^ b))) ^ (e & (a ^ (b ^ c)))) ^ (~d & (a ^ (b ^ (c ^ e))))) ^ (f & (a ^ (b ^ (c ^ (d ^ e))))));
}
static inline uint64_t cell469(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~b | (~c ^ (d & (f & (a | c))))) ^ (e & f));
}
static inline uint64_t cell470(uint64_t a, uint64_t b)
{
    return (b & ~a);
}
static inline uint64_t cell471(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell472(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell473(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell474(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & ((b & (c | (d | e))) | (~b & ((c & d) ^ (e & (c ^ d)))))) | (~a & (b | (c | (d | e))))) ^ (f & ((((b ^ c) ^ (a & (b | c))) ^ (d & ((b | ~a) ^ (c & (a ^ b))))) ^ (e & (((b | ~a) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell475(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (a ^ (b ^ (c ^ (d ^ (e ^ ~f)))));
}
static inline uint64_t cell476(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (((d ^ e) ^ (a & b)) ^ (c & (a ^ b)));
}
static inline uint64_t cell477(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((((a & c) ^ (d & (a ^ c))) ^ (f & (a ^ (c ^ d)))) ^ (~b & (a ^ (c ^ (d ^ f))))) ^ (e & (a ^ (b ^ (c ^ (d ^ f))))));
}
static inline uint64_t cell478(uint64_t a, uint64_t b, uint64_t c)
{
    return (c & (a ^ b));
}
static inline uint64_t cell479(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell480(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell481(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell482(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((e & ((a & (b | (c | d))) | (~a & ((b & c) ^ (d & (b ^ c)))))) | (~e & (a | (b | (c | d))))) ^ (f & ((((a ^ b) ^ (e & (a | b))) ^ (c & ((a | ~e) ^ (b & (a ^ e))))) ^ (d & (((a | ~e) ^ (b & (a ^ e))) ^ (c & (a ^ (b ^ e))))))));
}
static inline uint64_t cell483(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell484(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((d ^ (e ^ (b | c))) ^ (a & (b ^ c)));
}
static inline uint64_t cell485(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell486(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell487(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell488(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((b & ((a & (c | (d | e))) | (~a & ((c & d) ^ (e & (c ^ d)))))) | (~b & (a | (c | (d | e))))) ^ (f & ((((a ^ c) ^ (b & (a | c))) ^ (d & ((a | ~b) ^ (c & (a ^ b))))) ^ (e & (((a | ~b) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c))))))));
}
static inline uint64_t cell489(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((a | ~c) ^ (d & (b ^ (a & c))));
}
static inline uint64_t cell490(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | ~b)) ^ (d & (a ^ b))) ^ (~c & (a ^ (b ^ d)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell491(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell492(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((c ^ (b | ((e | f) ^ (d & (e ^ f))))) ^ (a & ((b ^ (e | f)) ^ (d & (e ^ f)))));
}
static inline uint64_t cell493(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell494(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell495(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((f & ((c & d) ^ (e & (c ^ d)))) ^ (~a & ((c & (d & e)) ^ (f & (c ^ (d ^ e)))))) ^ (~b & (((c & (d & e)) ^ (f & (c ^ (d ^ e)))) ^ (~a & ((f ^ (c & d)) ^ (e & (c ^ d)))))));
}
static inline uint64_t cell496(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return ((~a | (~b ^ (d & e))) ^ (c & (d ^ e)));
}
static inline uint64_t cell497(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (d & (a ^ b))) ^ (e & (a ^ (b ^ d)))) ^ (~c & (a ^ (b ^ (d ^ e)))));
}
static inline uint64_t cell498(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (c ^ (d ^ (e ^ (f ^ (a | b)))));
}
static inline uint64_t cell499(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a | ~f) ^ (d & (e ^ (a & f)))) ^ (b & (c ^ (e & ((a & d) ^ (f & (a ^ d)))))));
}
static inline uint64_t cell500(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~c | ~e) ^ (d & (f ^ (c & ((a & b) ^ (f & (a ^ b)))))));
}
static inline uint64_t cell501(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell502(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c & (d & e))) ^ (f & (((a & c) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (~b & (((a & (c & d)) ^ (e & ((a & c) ^ (d & (a ^ c))))) ^ (f & (a ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell503(uint64_t a, uint64_t b, uint64_t c)
{
    return ((a | c) ^ (b & (a ^ c)));
}
static inline uint64_t cell504(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ ~e))));
}
static inline uint64_t cell505(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | b)) ^ (c & (a ^ b))) ^ (d & (a ^ b))) ^ (e & (a ^ b)));
}
static inline uint64_t cell506(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d ^ (a & ((b & c) ^ (d & (b ^ c))))));
}
static inline uint64_t cell507(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~b | (d ^ ~f)) ^ (c & (d & (f | (a & b))))) ^ (e & (c ^ (a & ((b & (f & (c | d))) | (~b & (f | (c & d))))))));
}
static inline uint64_t cell508(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a & b)) ^ (d & (a ^ b))) ^ (e & (a ^ (b ^ d)))) ^ (~c & (a ^ (b ^ (d ^ e)))));
}
static inline uint64_t cell509(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((e ^ (f ^ (a | b))) ^ (c & d));
}
static inline uint64_t cell510(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((d & (~b ^ (e & (b | (a & f))))) ^ (c & (e ^ (f & ((b & (a | (d | e))) | (~b & (d & (a ^ e))))))));
}
static inline uint64_t cell511(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell512(uint64_t a, uint64_t b, uint64_t c)
{
    return (b & (c & ~a));
}
static inline uint64_t cell513(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((a & (c & (d & e))) ^ (f & (((a & c) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (~b & (((a & (c & d)) ^ (e & ((a & c) ^ (d & (a ^ c))))) ^ (f & (a ^ (c ^ (d ^ e)))))));
}
static inline uint64_t cell514(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((b | ~a) ^ (c & (d & (a ^ ~b))));
}
static inline uint64_t cell515(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell516(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (f ^ (a | ((d ^ e) ^ (b & c))));
}
static inline uint64_t cell517(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((~d | (e ^ ~f)) ^ (b & (e & (f | (c & d))))) ^ (a & (c & (f & (~d & (b ^ e))))));
}
static inline uint64_t cell518(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | ~b)) ^ (c & (a ^ b))) ^ (~d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell519(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((f ^ (b & (c ^ (a & (c & d))))) ^ (e & d));
}
static inline uint64_t cell520(uint64_t a, uint64_t b, uint64_t c)
{
    return (c ^ (a | b));
}
static inline uint64_t cell521(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (c & (~d ^ (e & (d | (a & b)))));
}
static inline uint64_t cell522(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (a & (b & (c & d)));
}
static inline uint64_t cell523(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell524(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((f & ((c & d) ^ (e & (c ^ d)))) ^ (~a & ((c & (d & e)) ^ (f & (c ^ (d ^ e)))))) ^ (~b & (((c & (d & e)) ^ (f & (c ^ (d ^ e)))) ^ (~a & ((f ^ (c & d)) ^ (e & (c ^ d)))))));
}
static inline uint64_t cell525(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((c | (~b | ~d)) ^ (e & (f & (~c ^ (d & ((a | b) ^ (c & a)))))));
}
static inline uint64_t cell526(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell527(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (b ^ (a | (c | d)));
}
static inline uint64_t cell528(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e & (d | (a & (b & c))));
}
static inline uint64_t cell529(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell530(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((f ^ (b & (c ^ (a & (c & d))))) ^ (e & d));
}
static inline uint64_t cell531(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (b ^ (a | (c | d)));
}
static inline uint64_t cell532(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (a & (b & (c & d)));
}
static inline uint64_t cell533(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return ((~a | ~b) ^ (c & d));
}
static inline uint64_t cell534(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((c | (d | (e | ~a))) ^ (f & (((c | ~a) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (b & (((c & (d & e)) ^ (~a & ((c & d) ^ (e & (c ^ d))))) ^ (~f & (a ^ (c ^ (d ^ ~e)))))));
}
static inline uint64_t cell535(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((c | (~b | ~d)) ^ (e & (f & (~c ^ (d & ((a | b) ^ (c & a)))))));
}
static inline uint64_t cell536(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (a ^ (b ^ (c ^ (d ^ e))));
}
static inline uint64_t cell537(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (b ^ (a | (c | d)));
}
static inline uint64_t cell538(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (c & (d ^ (a & (b & d))));
}
static inline uint64_t cell539(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((((f ^ (a | b)) ^ (c & (a ^ b))) ^ (d & (a ^ (b ^ c)))) ^ (e & (a ^ (b ^ (c ^ d)))));
}
static inline uint64_t cell540(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (b ^ (a | (c | d)));
}
static inline uint64_t cell541(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return (((c | (d | (e | ~a))) ^ (f & (((c | ~a) ^ (d & (a ^ c))) ^ (e & (a ^ (c ^ d)))))) ^ (b & (((c & (d & e)) ^ (~a & ((c & d) ^ (e & (c ^ d))))) ^ (~f & (a ^ (c ^ (d ^ ~e)))))));
}
static inline uint64_t cell542(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (e ^ (d & (~c | (a & b))));
}
static inline uint64_t cell543(uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    return (b ^ (a | (c | d)));
}
static inline uint64_t cell544(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f)
{
    return ((~e & ~f) ^ (c & ((d | (e ^ f)) ^ (a & (b & (d & (e ^ f)))))));
}
static int leaf_truth(const uint64_t masks[6])
{
    if (cell0(masks[0], masks[1])!=UINT64_C(0x4444444444444444)) return 0;
    if (cell1(masks[0], masks[1], masks[2])!=UINT64_C(0x6060606060606060)) return 0;
    if (cell2(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x3c503c503c503c50)) return 0;
    if (cell3(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x2278788822787888)) return 0;
    if (cell4(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x0c1d3f95b7c0c0c0)) return 0;
    if (cell5(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x55610f33630fb3ff)) return 0;
    if (cell6(masks[0], masks[1], masks[2])!=UINT64_C(0x8787878787878787)) return 0;
    if (cell7(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfd30d3800ff03300)) return 0;
    if (cell8(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell9(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xbf4040bfbf4040bf)) return 0;
    if (cell10(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3313007fc0ffffff)) return 0;
    if (cell11(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell12(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x7887788778877887)) return 0;
    if (cell13(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x2bd42bd42bd42bd4)) return 0;
    if (cell14(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8eee8eee8eee8eee)) return 0;
    if (cell15(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xf07000f0f07000f0)) return 0;
    if (cell16(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x300fc0ff8f0f7fff)) return 0;
    if (cell17(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x7888877787777888)) return 0;
    if (cell18(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3c3c693c693c6969)) return 0;
    if (cell19(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xff800000ff800000)) return 0;
    if (cell20(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell21(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell22(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd4444ddd4ddd4ddd)) return 0;
    if (cell23(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8778788778878778)) return 0;
    if (cell24(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x1e1e1e781e1e1e78)) return 0;
    if (cell25(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8ef3e730e730710c)) return 0;
    if (cell26(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell27(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x300fc0ff8f0f7fff)) return 0;
    if (cell28(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8777788878888777)) return 0;
    if (cell29(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3c3c3c693c696969)) return 0;
    if (cell30(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell31(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell32(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x7f57575557555505)) return 0;
    if (cell33(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell34(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8888eee8eee8eee)) return 0;
    if (cell35(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell36(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x1e1e1e781e1e1e78)) return 0;
    if (cell37(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell38(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell39(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell40(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell41(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0xb44bb44bb44bb44b)) return 0;
    if (cell42(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3c3c3c693c696969)) return 0;
    if (cell43(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0xe8eee8eee8eee8ee)) return 0;
    if (cell44(masks[0], masks[1], masks[2])!=UINT64_C(0x6060606060606060)) return 0;
    if (cell45(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell46(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell47(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell48(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell49(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell50(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x1ee11ee11ee17887)) return 0;
    if (cell51(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0xc3afc3afc3afc3af)) return 0;
    if (cell52(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd442422b2bbdbdd4)) return 0;
    if (cell53(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell54(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell55(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell56(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell57(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell58(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell59(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xdd878777dd878777)) return 0;
    if (cell60(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell61(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell62(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4d4404000)) return 0;
    if (cell63(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell64(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell65(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell66(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xf3e2c06a483f3f3f)) return 0;
    if (cell67(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell68(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell69(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell70(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell71(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell72(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell73(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell74(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x55610f33630fb3ff)) return 0;
    if (cell75(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell76(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell77(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell78(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell79(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell80(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell81(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell82(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4ddbdbb2dbb2b224)) return 0;
    if (cell83(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfd30d3800ff03300)) return 0;
    if (cell84(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell85(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell86(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell87(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell88(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell89(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xe81717e8e81717e8)) return 0;
    if (cell90(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3313007fc0ffffff)) return 0;
    if (cell91(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd442422b2bbdbdd4)) return 0;
    if (cell92(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell93(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell94(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell95(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell96(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2fbb2b220)) return 0;
    if (cell97(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell98(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell99(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x2bd4d42b2bd4d42b)) return 0;
    if (cell100(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4ddbdbb2dbb2b224)) return 0;
    if (cell101(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4d4404000)) return 0;
    if (cell102(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xf07000f0f07000f0)) return 0;
    if (cell103(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell104(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell105(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell106(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell107(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell108(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell109(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell110(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xe81717e8e81717e8)) return 0;
    if (cell111(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell112(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2fbb2b220)) return 0;
    if (cell113(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell114(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell115(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell116(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell117(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell118(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xff800000ff800000)) return 0;
    if (cell119(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2bbdbdd4d442422b)) return 0;
    if (cell120(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell121(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell122(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell123(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x2bd4d42b2bd4d42b)) return 0;
    if (cell124(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell125(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd4404000fffdfdd4)) return 0;
    if (cell126(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell127(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell128(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell129(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell130(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell131(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell132(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4ddbdbb2dbb2b224)) return 0;
    if (cell133(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell134(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell135(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell136(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell137(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x81e817817e17e87e)) return 0;
    if (cell138(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell139(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell140(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell141(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd442422b2bbdbdd4)) return 0;
    if (cell142(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2fbb2b220)) return 0;
    if (cell143(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell144(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell145(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell146(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell147(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x177e7ee87ee8e881)) return 0;
    if (cell148(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell149(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell150(masks[0], masks[1])!=UINT64_C(0x4444444444444444)) return 0;
    if (cell151(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell152(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell153(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4d4404000)) return 0;
    if (cell154(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell155(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell156(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2b2202000)) return 0;
    if (cell157(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell158(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell159(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xe81717e8e81717e8)) return 0;
    if (cell160(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell161(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell162(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8fee8e880)) return 0;
    if (cell163(masks[0], masks[1], masks[2])!=UINT64_C(0x6060606060606060)) return 0;
    if (cell164(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell165(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell166(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xb224244d4ddbdbb2)) return 0;
    if (cell167(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell168(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell169(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell170(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell171(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell172(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x2bd4d42b2bd4d42b)) return 0;
    if (cell173(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell174(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell175(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell176(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell177(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2b2202000)) return 0;
    if (cell178(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell179(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell180(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell181(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0xc3afc3afc3afc3af)) return 0;
    if (cell182(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd442422b2bbdbdd4)) return 0;
    if (cell183(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell184(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell185(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell186(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell187(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell188(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell189(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell190(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell191(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell192(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell193(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xdd878777dd878777)) return 0;
    if (cell194(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell195(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4d4404000)) return 0;
    if (cell196(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell197(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell198(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell199(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell200(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell201(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xf3e2c06a483f3f3f)) return 0;
    if (cell202(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell203(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell204(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell205(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell206(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell207(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell208(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell209(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell210(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell211(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell212(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell213(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell214(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell215(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell216(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell217(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell218(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell219(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell220(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell221(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x55610f33630fb3ff)) return 0;
    if (cell222(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell223(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell224(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell225(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell226(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell227(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell228(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell229(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell230(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2bbdbdd4bdd4d442)) return 0;
    if (cell231(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfd30d3800ff03300)) return 0;
    if (cell232(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell233(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell234(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell235(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell236(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell237(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell238(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell239(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell240(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell241(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell242(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell243(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4ddbdbb2dbb2b224)) return 0;
    if (cell244(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3313007fc0ffffff)) return 0;
    if (cell245(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell246(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell247(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell248(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell249(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell250(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell251(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4fdd4d440)) return 0;
    if (cell252(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2bbdbdd4bdd4d442)) return 0;
    if (cell253(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell254(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell255(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x5800780078007000)) return 0;
    if (cell256(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell257(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xe81717e8e81717e8)) return 0;
    if (cell258(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe78e8e1871e7e78e)) return 0;
    if (cell259(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2fbb2b220)) return 0;
    if (cell260(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x71e7e78ee78e8e18)) return 0;
    if (cell261(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xf07000f0f07000f0)) return 0;
    if (cell262(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell263(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell264(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell265(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell266(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell267(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell268(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4fdd4d440)) return 0;
    if (cell269(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell270(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell271(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell272(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbfff40004000bfff)) return 0;
    if (cell273(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xd42b2bd4d42b2bd4)) return 0;
    if (cell274(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8eeeeeeeeeeeeee)) return 0;
    if (cell275(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xff800000ff800000)) return 0;
    if (cell276(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2bbdbdd4d442422b)) return 0;
    if (cell277(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe880fee8fee8fffe)) return 0;
    if (cell278(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell279(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2bbdbdd4bdd4d442)) return 0;
    if (cell280(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell281(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell282(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell283(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell284(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell285(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfee8e880fffefee8)) return 0;
    if (cell286(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell287(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell288(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell289(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell290(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell291(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x2bd4d42b2bd4d42b)) return 0;
    if (cell292(masks[0], masks[1], masks[2])!=UINT64_C(0xe8e8e8e8e8e8e8e8)) return 0;
    if (cell293(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xdbb24ddb244db224)) return 0;
    if (cell294(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4ddbdbb2dbb2b224)) return 0;
    if (cell295(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell296(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell297(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell298(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell299(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell300(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell301(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4fdd4d440)) return 0;
    if (cell302(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell303(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell304(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd4404000fffdfdd4)) return 0;
    if (cell305(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell306(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbfff40004000bfff)) return 0;
    if (cell307(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell308(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8eeeeeeeeeeeeee)) return 0;
    if (cell309(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell310(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell311(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell312(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell313(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell314(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2fbb2b220)) return 0;
    if (cell315(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x177e7ee87ee8e881)) return 0;
    if (cell316(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell317(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell318(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2b020200ffbfbf2b)) return 0;
    if (cell319(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell320(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd442422b2bbdbdd4)) return 0;
    if (cell321(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell322(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell323(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell324(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8e18187171e7e78e)) return 0;
    if (cell325(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x7ee8e881177e7ee8)) return 0;
    if (cell326(masks[0], masks[1])!=UINT64_C(0x4444444444444444)) return 0;
    if (cell327(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell328(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell329(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell330(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell331(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8fee8e880)) return 0;
    if (cell332(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell333(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell334(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x4000400040004000)) return 0;
    if (cell335(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4d4404000)) return 0;
    if (cell336(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell337(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell338(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell339(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x42d42b42bd2bd4bd)) return 0;
    if (cell340(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfee8e880fffefee8)) return 0;
    if (cell341(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2bbdbdd4bdd4d442)) return 0;
    if (cell342(masks[0], masks[1], masks[2])!=UINT64_C(0x6060606060606060)) return 0;
    if (cell343(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell344(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell345(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell346(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell347(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell348(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell349(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2b2202000)) return 0;
    if (cell350(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell351(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell352(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell353(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x24b24d24db4db2db)) return 0;
    if (cell354(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfff7f77171101000)) return 0;
    if (cell355(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell356(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell357(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell358(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4fdd4d440)) return 0;
    if (cell359(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell360(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0xc3afc3afc3afc3af)) return 0;
    if (cell361(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd442422b2bbdbdd4)) return 0;
    if (cell362(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell363(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbfff40004000bfff)) return 0;
    if (cell364(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell365(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8eeeeeeeeeeeeee)) return 0;
    if (cell366(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffdfdd4d4404000)) return 0;
    if (cell367(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xdd878777dd878777)) return 0;
    if (cell368(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell369(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell370(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell371(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell372(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell373(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell374(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x177e7ee87ee8e881)) return 0;
    if (cell375(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xffbfbf2b2b020200)) return 0;
    if (cell376(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell377(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell378(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell379(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x188e7118e7718ee7)) return 0;
    if (cell380(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell381(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell382(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell383(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xf3e2c06a483f3f3f)) return 0;
    if (cell384(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8818117177e7ee8)) return 0;
    if (cell385(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8fee8e880)) return 0;
    if (cell386(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell387(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell388(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell389(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xffbfbf2b2b020200)) return 0;
    if (cell390(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell391(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x55610f33630fb3ff)) return 0;
    if (cell392(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell393(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell394(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell395(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell396(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffefee8e8808000)) return 0;
    if (cell397(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell398(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x7ee8e881177e7ee8)) return 0;
    if (cell399(masks[0], masks[1], masks[2])!=UINT64_C(0x9696969696969696)) return 0;
    if (cell400(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell401(masks[0], masks[1], masks[2])!=UINT64_C(0x7171717171717171)) return 0;
    if (cell402(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfee8e880fffefee8)) return 0;
    if (cell403(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfd30d3800ff03300)) return 0;
    if (cell404(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell405(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell406(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell407(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell408(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4ddbdbb2dbb2b224)) return 0;
    if (cell409(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell410(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbfff40004000bfff)) return 0;
    if (cell411(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell412(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe8eeeeeeeeeeeeee)) return 0;
    if (cell413(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3313007fc0ffffff)) return 0;
    if (cell414(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell415(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell416(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell417(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell418(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell419(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell420(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2fbb2b220)) return 0;
    if (cell421(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbdd4d4422bbdbdd4)) return 0;
    if (cell422(masks[0], masks[1], masks[2])!=UINT64_C(0x6969696969696969)) return 0;
    if (cell423(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell424(masks[0], masks[1], masks[2])!=UINT64_C(0xb2b2b2b2b2b2b2b2)) return 0;
    if (cell425(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe78e8e1871e7e78e)) return 0;
    if (cell426(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xf07000f0f07000f0)) return 0;
    if (cell427(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell428(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell429(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell430(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell431(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell432(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell433(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfdd4d440fffdfdd4)) return 0;
    if (cell434(masks[0], masks[1], masks[2])!=UINT64_C(0x6969696969696969)) return 0;
    if (cell435(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell436(masks[0], masks[1], masks[2])!=UINT64_C(0xd4d4d4d4d4d4d4d4)) return 0;
    if (cell437(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe880fee8fee8fffe)) return 0;
    if (cell438(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xff800000ff800000)) return 0;
    if (cell439(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell440(masks[0], masks[1])!=UINT64_C(0x8888888888888888)) return 0;
    if (cell441(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell442(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell443(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell444(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x6996966996696996)) return 0;
    if (cell445(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbdd4d4422bbdbdd4)) return 0;
    if (cell446(masks[0], masks[1], masks[2])!=UINT64_C(0x6969696969696969)) return 0;
    if (cell447(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell448(masks[0], masks[1], masks[2])!=UINT64_C(0xb2b2b2b2b2b2b2b2)) return 0;
    if (cell449(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xdb4d4d24b2dbdb4d)) return 0;
    if (cell450(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfdd4d440fffdfdd4)) return 0;
    if (cell451(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell452(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell453(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell454(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell455(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell456(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell457(masks[0], masks[1], masks[2])!=UINT64_C(0x6969696969696969)) return 0;
    if (cell458(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell459(masks[0], masks[1], masks[2])!=UINT64_C(0xd4d4d4d4d4d4d4d4)) return 0;
    if (cell460(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x483f3f3f483f3f3f)) return 0;
    if (cell461(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell462(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell463(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell464(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xd440fdd4fdd4fffd)) return 0;
    if (cell465(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xbdd4d4422bbdbdd4)) return 0;
    if (cell466(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell467(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x17e8e81717e8e817)) return 0;
    if (cell468(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe87e81e87e17e87e)) return 0;
    if (cell469(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x08c0f73f3f3f3f3f)) return 0;
    if (cell470(masks[0], masks[1])!=UINT64_C(0x4444444444444444)) return 0;
    if (cell471(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell472(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell473(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell474(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfdd4d440fffdfdd4)) return 0;
    if (cell475(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x9669699669969669)) return 0;
    if (cell476(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xe81717e8e81717e8)) return 0;
    if (cell477(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xdbb24ddbb224dbb2)) return 0;
    if (cell478(masks[0], masks[1], masks[2])!=UINT64_C(0x6060606060606060)) return 0;
    if (cell479(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell480(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell481(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell482(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe880fee8fee8fffe)) return 0;
    if (cell483(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell484(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xd42b2bd4d42b2bd4)) return 0;
    if (cell485(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell486(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell487(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell488(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfbb2b220fffbfbb2)) return 0;
    if (cell489(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0xc3afc3afc3afc3af)) return 0;
    if (cell490(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x42d42b42bd2bd4bd)) return 0;
    if (cell491(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell492(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x2d2db42db42db4b4)) return 0;
    if (cell493(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell494(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell495(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfff7f77171101000)) return 0;
    if (cell496(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xdd878777dd878777)) return 0;
    if (cell497(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8e18187171e7e78e)) return 0;
    if (cell498(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xe11e1ee11ee1e11e)) return 0;
    if (cell499(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xf3e2c06a483f3f3f)) return 0;
    if (cell500(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x100fe0ff8f0f7fff)) return 0;
    if (cell501(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell502(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2b2202000)) return 0;
    if (cell503(masks[0], masks[1], masks[2])!=UINT64_C(0xb2b2b2b2b2b2b2b2)) return 0;
    if (cell504(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x6996966969969669)) return 0;
    if (cell505(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x711717718ee8e88e)) return 0;
    if (cell506(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x5780000057800000)) return 0;
    if (cell507(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x55610f33630fb3ff)) return 0;
    if (cell508(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8e18187171e7e78e)) return 0;
    if (cell509(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x1eeee111e1111eee)) return 0;
    if (cell510(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfd30d3800ff03300)) return 0;
    if (cell511(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell512(masks[0], masks[1], masks[2])!=UINT64_C(0x4040404040404040)) return 0;
    if (cell513(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfffbfbb2b2202000)) return 0;
    if (cell514(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x4ddd4ddd4ddd4ddd)) return 0;
    if (cell515(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell516(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x15404015eabfbfea)) return 0;
    if (cell517(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x3313007fc0ffffff)) return 0;
    if (cell518(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x4d2424b2b2dbdb4d)) return 0;
    if (cell519(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x403fbf3fbfc040c0)) return 0;
    if (cell520(masks[0], masks[1], masks[2])!=UINT64_C(0x1e1e1e1e1e1e1e1e)) return 0;
    if (cell521(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xf07000f0f07000f0)) return 0;
    if (cell522(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8000800080008000)) return 0;
    if (cell523(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell524(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xfff7f77171101000)) return 0;
    if (cell525(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xb2f0f3fff3fff3ff)) return 0;
    if (cell526(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell527(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x3336333633363336)) return 0;
    if (cell528(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0xff800000ff800000)) return 0;
    if (cell529(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8ee7e7717118188e)) return 0;
    if (cell530(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x403fbf3fbfc040c0)) return 0;
    if (cell531(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x3336333633363336)) return 0;
    if (cell532(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8000800080008000)) return 0;
    if (cell533(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x8777877787778777)) return 0;
    if (cell534(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x71101000fff7f771)) return 0;
    if (cell535(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xb2f0f3fff3fff3ff)) return 0;
    if (cell536(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x9669699696696996)) return 0;
    if (cell537(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x3336333633363336)) return 0;
    if (cell538(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x7000700070007000)) return 0;
    if (cell539(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x8ee7e7717118188e)) return 0;
    if (cell540(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x3336333633363336)) return 0;
    if (cell541(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0x71101000fff7f771)) return 0;
    if (cell542(masks[0], masks[1], masks[2], masks[3], masks[4])!=UINT64_C(0x70ff8f0070ff8f00)) return 0;
    if (cell543(masks[0], masks[1], masks[2], masks[3])!=UINT64_C(0x3336333633363336)) return 0;
    if (cell544(masks[0], masks[1], masks[2], masks[3], masks[4], masks[5])!=UINT64_C(0xf00070f070f00fff)) return 0;
    return 1;
}
static void leaf_compute(const uint64_t x[32], uint64_t y[64])
{
    const uint64_t w0=cell0(x[0], x[1]);
    const uint64_t w1=cell1(x[1], x[2], x[0]);
    const uint64_t w2=cell2(x[1], x[3], x[2], x[0]);
    const uint64_t w3=cell3(x[0], x[4], x[1], x[2], x[3]);
    const uint64_t w4=cell4(x[2], x[0], x[5], x[1], x[4], x[3]);
    const uint64_t w5=cell5(x[0], x[2], x[1], x[4], x[5], x[3]);
    const uint64_t w6=cell6(x[0], x[6], w5);
    const uint64_t w7=cell7(x[0], x[3], x[5], x[4], x[2], x[1]);
    const uint64_t w8=cell8(x[0], x[7], x[1], x[6]);
    const uint64_t w9=cell9(w5, x[0], x[6], w7, w8);
    const uint64_t w10=cell10(x[0], x[2], x[1], x[3], x[5], x[4]);
    const uint64_t w11=cell11(x[6], x[0], x[8], x[1], x[7]);
    const uint64_t w12=cell12(x[2], x[6], w10, w11);
    const uint64_t w13=cell13(w7, w8, w9, w12);
    const uint64_t w14=cell14(w10, w11, x[2], x[6]);
    const uint64_t w15=cell15(x[2], x[1], x[5], x[4], x[3]);
    const uint64_t w16=cell16(x[6], x[7], x[0], x[1], x[9], x[8]);
    const uint64_t w17=cell17(x[2], x[7], x[3], x[6], w15, w16);
    const uint64_t w18=cell18(w12, w14, w17, w7, w8, w9);
    const uint64_t w19=cell19(x[1], x[2], x[3], x[4], x[5]);
    const uint64_t w20=cell20(x[6], x[2], x[8], x[3], x[7]);
    const uint64_t w21=cell21(w16, x[8], x[0], x[1], x[10], x[9]);
    const uint64_t w22=cell22(w15, w16, x[2], x[7], x[3], x[6]);
    const uint64_t w23=cell23(x[4], x[6], w19, w20, w21, w22);
    const uint64_t w24=cell24(w14, w17, w23, w12, w13);
    const uint64_t w25=cell25(x[4], w19, w20, x[6], w21, w22);
    const uint64_t w26=cell26(w21, x[9], x[0], x[1], x[11], x[10]);
    const uint64_t w27=cell27(x[6], x[7], x[2], x[3], x[9], x[8]);
    const uint64_t w28=cell28(x[4], x[7], x[5], x[6], w26, w27);
    const uint64_t w29=cell29(w23, w25, w28, w14, w17, w18);
    const uint64_t w30=cell30(x[6], x[4], x[8], x[5], x[7]);
    const uint64_t w31=cell31(w27, x[8], x[2], x[3], x[10], x[9]);
    const uint64_t w32=cell32(x[6], x[4], w19, w20, w21, w22);
    const uint64_t w33=cell33(w26, x[10], x[0], x[1], x[12], x[11]);
    const uint64_t w34=cell34(w26, w27, x[4], x[7], x[5], x[6]);
    const uint64_t w35=cell35(w30, w31, w32, w33, w34);
    const uint64_t w36=cell36(w25, w28, w35, w23, w24);
    const uint64_t w37=cell37(x[6], x[5], x[8], x[7], x[9], x[4]);
    const uint64_t w38=cell38(w30, w31, w32, w33, w34, w37);
    const uint64_t w39=cell39(w33, x[11], x[0], x[1], x[13], x[12]);
    const uint64_t w40=cell40(w31, x[9], x[2], x[3], x[11], x[10]);
    const uint64_t w41=cell41(x[6], x[7], w39, w40);
    const uint64_t w42=cell42(w35, w38, w41, w25, w28, w29);
    const uint64_t w43=cell43(w39, w40, x[6], x[7]);
    const uint64_t w44=cell44(x[7], x[8], x[6]);
    const uint64_t w45=cell45(w37, x[8], x[4], x[5], x[10], x[9]);
    const uint64_t w46=cell46(w40, x[10], x[2], x[3], x[12], x[11]);
    const uint64_t w47=cell47(w30, w31, w32, w33, w34, w37);
    const uint64_t w48=cell48(w39, x[12], x[0], x[1], x[14], x[13]);
    const uint64_t w49=cell49(w44, w45, w46, w47, w48);
    const uint64_t w50=cell50(w38, w41, w43, w49, w35, w36);
    const uint64_t w51=cell51(x[7], x[9], x[8], x[6]);
    const uint64_t w52=cell52(w44, w45, w46, w47, w48, w51);
    const uint64_t w53=cell53(w45, x[9], x[4], x[5], x[11], x[10]);
    const uint64_t w54=cell54(w46, x[11], x[2], x[3], x[13], x[12]);
    const uint64_t w55=cell55(w48, x[13], x[0], x[1], x[15], x[14]);
    const uint64_t w56=cell56(w53, w54, w55);
    const uint64_t w57=cell57(w43, w49, w50, w52, w56);
    const uint64_t w58=cell58(w53, w54, w55);
    const uint64_t w59=cell59(x[6], x[10], x[7], x[8], x[9]);
    const uint64_t w60=cell60(w53, x[10], x[4], x[5], x[12], x[11]);
    const uint64_t w61=cell61(w54, x[12], x[2], x[3], x[14], x[13]);
    const uint64_t w62=cell62(w44, w45, w46, w47, w48, w51);
    const uint64_t w63=cell63(w55, x[14], x[0], x[1], x[16], x[15]);
    const uint64_t w64=cell64(w59, w60, w61, w62, w63);
    const uint64_t w65=cell65(w52, w56, w57, w58, w64);
    const uint64_t w66=cell66(x[8], x[6], x[11], x[7], x[10], x[9]);
    const uint64_t w67=cell67(w59, w60, w61, w62, w63, w66);
    const uint64_t w68=cell68(w60, x[11], x[4], x[5], x[13], x[12]);
    const uint64_t w69=cell69(w61, x[13], x[2], x[3], x[15], x[14]);
    const uint64_t w70=cell70(w63, x[15], x[0], x[1], x[17], x[16]);
    const uint64_t w71=cell71(w68, w69, w70);
    const uint64_t w72=cell72(w58, w64, w65, w67, w71);
    const uint64_t w73=cell73(w68, w69, w70);
    const uint64_t w74=cell74(x[6], x[8], x[7], x[10], x[11], x[9]);
    const uint64_t w75=cell75(x[6], x[12]);
    const uint64_t w76=cell76(w68, x[12], x[4], x[5], x[14], x[13]);
    const uint64_t w77=cell77(w69, x[14], x[2], x[3], x[16], x[15]);
    const uint64_t w78=cell78(w59, w60, w61, w62, w63, w66);
    const uint64_t w79=cell79(w70, x[16], x[0], x[1], x[18], x[17]);
    const uint64_t w80=cell80(w74, w75, w76, w77, w78, w79);
    const uint64_t w81=cell81(w67, w71, w72, w73, w80);
    const uint64_t w82=cell82(w74, w75, w76, w77, w78, w79);
    const uint64_t w83=cell83(x[6], x[9], x[11], x[10], x[8], x[7]);
    const uint64_t w84=cell84(x[6], x[13], x[7], x[12]);
    const uint64_t w85=cell85(w76, x[13], x[4], x[5], x[15], x[14]);
    const uint64_t w86=cell86(w77, x[15], x[2], x[3], x[17], x[16]);
    const uint64_t w87=cell87(w79, x[17], x[0], x[1], x[19], x[18]);
    const uint64_t w88=cell88(w83, w84, w85, w86, w87);
    const uint64_t w89=cell89(w73, w80, w81, w82, w88);
    const uint64_t w90=cell90(x[6], x[8], x[7], x[9], x[11], x[10]);
    const uint64_t w91=cell91(w83, w84, w85, w86, w87, w90);
    const uint64_t w92=cell92(x[12], x[6], x[14], x[7], x[13]);
    const uint64_t w93=cell93(x[8], x[12]);
    const uint64_t w94=cell94(w85, x[14], x[4], x[5], x[16], x[15]);
    const uint64_t w95=cell95(w86, x[16], x[2], x[3], x[18], x[17]);
    const uint64_t w96=cell96(w74, w75, w76, w77, w78, w79);
    const uint64_t w97=cell97(w87, x[18], x[0], x[1], x[20], x[19]);
    const uint64_t w98=cell98(w92, w93, w94, w95, w96, w97);
    const uint64_t w99=cell99(w82, w88, w89, w91, w98);
    const uint64_t w100=cell100(w92, w93, w94, w95, w96, w97);
    const uint64_t w101=cell101(w83, w84, w85, w86, w87, w90);
    const uint64_t w102=cell102(x[8], x[7], x[11], x[10], x[9]);
    const uint64_t w103=cell103(x[12], x[7], x[14], x[13], x[15], x[6]);
    const uint64_t w104=cell104(x[8], x[13], x[9], x[12]);
    const uint64_t w105=cell105(w94, x[15], x[4], x[5], x[17], x[16]);
    const uint64_t w106=cell106(w95, x[17], x[2], x[3], x[19], x[18]);
    const uint64_t w107=cell107(w102, w103, w104, w105, w106);
    const uint64_t w108=cell108(w97, x[19], x[0], x[1], x[21], x[20]);
    const uint64_t w109=cell109(w101, w107, w108);
    const uint64_t w110=cell110(w91, w98, w99, w100, w109);
    const uint64_t w111=cell111(w101, w107, w108);
    const uint64_t w112=cell112(w92, w93, w94, w95, w96, w97);
    const uint64_t w113=cell113(x[12], x[8], x[14], x[9], x[13]);
    const uint64_t w114=cell114(x[10], x[12]);
    const uint64_t w115=cell115(w103, x[14], x[6], x[7], x[16], x[15]);
    const uint64_t w116=cell116(w105, x[16], x[4], x[5], x[18], x[17]);
    const uint64_t w117=cell117(w106, x[18], x[2], x[3], x[20], x[19]);
    const uint64_t w118=cell118(x[7], x[8], x[9], x[10], x[11]);
    const uint64_t w119=cell119(w102, w103, w104, w105, w106, w118);
    const uint64_t w120=cell120(w113, w114, w115, w116, w117, w119);
    const uint64_t w121=cell121(w108, x[20], x[0], x[1], x[22], x[21]);
    const uint64_t w122=cell122(w112, w120, w121);
    const uint64_t w123=cell123(w100, w109, w110, w111, w122);
    const uint64_t w124=cell124(w112, w120, w121);
    const uint64_t w125=cell125(w102, w103, w104, w105, w106, w118);
    const uint64_t w126=cell126(x[12], x[9], x[14], x[13], x[15], x[8]);
    const uint64_t w127=cell127(x[10], x[13], x[11], x[12]);
    const uint64_t w128=cell128(w115, x[15], x[6], x[7], x[17], x[16]);
    const uint64_t w129=cell129(w116, x[17], x[4], x[5], x[19], x[18]);
    const uint64_t w130=cell130(x[12], w126, w127, w128, w129);
    const uint64_t w131=cell131(w117, x[19], x[2], x[3], x[21], x[20]);
    const uint64_t w132=cell132(w113, w114, w115, w116, w117, w119);
    const uint64_t w133=cell133(w121, x[21], x[0], x[1], x[23], x[22]);
    const uint64_t w134=cell134(w125, w130, w131, w132, w133);
    const uint64_t w135=cell135(w111, w122, w123, w124, w134);
    const uint64_t w136=cell136(w126, x[14], x[8], x[9], x[16], x[15]);
    const uint64_t w137=cell137(w125, w130, w131, w132, w133, w136);
    const uint64_t w138=cell138(w128, x[16], x[6], x[7], x[18], x[17]);
    const uint64_t w139=cell139(w129, x[18], x[4], x[5], x[20], x[19]);
    const uint64_t w140=cell140(x[12], x[10], x[14], x[11], x[13]);
    const uint64_t w141=cell141(x[12], w126, w127, w128, w129, w140);
    const uint64_t w142=cell142(w113, w114, w115, w116, w117, w119);
    const uint64_t w143=cell143(w131, x[20], x[2], x[3], x[22], x[21]);
    const uint64_t w144=cell144(w133, x[22], x[0], x[1], x[24], x[23]);
    const uint64_t w145=cell145(w138, w139, w141, w142, w143, w144);
    const uint64_t w146=cell146(w124, w134, w135, w137, w145);
    const uint64_t w147=cell147(w138, w139, w141, w142, w143, w144);
    const uint64_t w148=cell148(w139, x[19], x[4], x[5], x[21], x[20]);
    const uint64_t w149=cell149(x[12], x[11], x[14], x[13], x[15], x[10]);
    const uint64_t w150=cell150(x[12], x[13]);
    const uint64_t w151=cell151(w136, x[15], x[8], x[9], x[17], x[16]);
    const uint64_t w152=cell152(w138, x[17], x[6], x[7], x[19], x[18]);
    const uint64_t w153=cell153(x[12], w126, w127, w128, w129, w140);
    const uint64_t w154=cell154(w149, w150, w151, w152, w153);
    const uint64_t w155=cell155(w143, x[21], x[2], x[3], x[23], x[22]);
    const uint64_t w156=cell156(w125, w132, w130, w131, w133, w136);
    const uint64_t w157=cell157(w144, x[23], x[0], x[1], x[25], x[24]);
    const uint64_t w158=cell158(w148, w154, w155, w156, w157);
    const uint64_t w159=cell159(w137, w145, w146, w147, w158);
    const uint64_t w160=cell160(w151, x[16], x[8], x[9], x[18], x[17]);
    const uint64_t w161=cell161(w148, w154, w155, w156, w157, w160);
    const uint64_t w162=cell162(w138, w139, w141, w142, w143, w144);
    const uint64_t w163=cell163(x[13], x[14], x[12]);
    const uint64_t w164=cell164(w152, x[18], x[6], x[7], x[20], x[19]);
    const uint64_t w165=cell165(w149, x[14], x[10], x[11], x[16], x[15]);
    const uint64_t w166=cell166(w149, w150, w151, w152, w153, w165);
    const uint64_t w167=cell167(w148, x[20], x[4], x[5], x[22], x[21]);
    const uint64_t w168=cell168(w155, x[22], x[2], x[3], x[24], x[23]);
    const uint64_t w169=cell169(w163, w164, w166, w167, w168);
    const uint64_t w170=cell170(w157, x[24], x[0], x[1], x[26], x[25]);
    const uint64_t w171=cell171(w162, w169, w170);
    const uint64_t w172=cell172(w147, w158, w159, w161, w171);
    const uint64_t w173=cell173(w162, w169, w170);
    const uint64_t w174=cell174(w165, x[15], x[10], x[11], x[17], x[16]);
    const uint64_t w175=cell175(w160, x[17], x[8], x[9], x[19], x[18]);
    const uint64_t w176=cell176(w164, x[19], x[6], x[7], x[21], x[20]);
    const uint64_t w177=cell177(w149, w150, w151, w152, w153, w165);
    const uint64_t w178=cell178(w167, x[21], x[4], x[5], x[23], x[22]);
    const uint64_t w179=cell179(w174, w175, w176, w177, w178);
    const uint64_t w180=cell180(w168, x[23], x[2], x[3], x[25], x[24]);
    const uint64_t w181=cell181(x[13], x[15], x[14], x[12]);
    const uint64_t w182=cell182(w163, w164, w166, w167, w168, w181);
    const uint64_t w183=cell183(w148, w154, w155, w156, w157, w160);
    const uint64_t w184=cell184(w170, x[25], x[0], x[1], x[27], x[26]);
    const uint64_t w185=cell185(w179, w180, w182, w183, w184);
    const uint64_t w186=cell186(w161, w171, w172, w173, w185);
    const uint64_t w187=cell187(w174, x[16], x[10], x[11], x[18], x[17]);
    const uint64_t w188=cell188(w179, w180, w182, w183, w184, w187);
    const uint64_t w189=cell189(w180, x[24], x[2], x[3], x[26], x[25]);
    const uint64_t w190=cell190(w175, x[18], x[8], x[9], x[20], x[19]);
    const uint64_t w191=cell191(w176, x[20], x[6], x[7], x[22], x[21]);
    const uint64_t w192=cell192(w178, x[22], x[4], x[5], x[24], x[23]);
    const uint64_t w193=cell193(x[12], x[16], x[13], x[14], x[15]);
    const uint64_t w194=cell194(w174, w175, w176, w177, w178, w193);
    const uint64_t w195=cell195(w163, w164, w166, w167, w168, w181);
    const uint64_t w196=cell196(w190, w191, w192, w194, w195);
    const uint64_t w197=cell197(w184, x[26], x[0], x[1], x[28], x[27]);
    const uint64_t w198=cell198(w189, w196, w197);
    const uint64_t w199=cell199(w173, w185, w186, w188, w198);
    const uint64_t w200=cell200(w189, w196, w197);
    const uint64_t w201=cell201(x[14], x[12], x[17], x[13], x[16], x[15]);
    const uint64_t w202=cell202(w190, w191, w192, w194, w195, w201);
    const uint64_t w203=cell203(w187, x[17], x[10], x[11], x[19], x[18]);
    const uint64_t w204=cell204(w190, x[19], x[8], x[9], x[21], x[20]);
    const uint64_t w205=cell205(w191, x[21], x[6], x[7], x[23], x[22]);
    const uint64_t w206=cell206(w174, w175, w176, w177, w178, w193);
    const uint64_t w207=cell207(w192, x[23], x[4], x[5], x[25], x[24]);
    const uint64_t w208=cell208(w203, w204, w205, w206, w207);
    const uint64_t w209=cell209(w189, x[25], x[2], x[3], x[27], x[26]);
    const uint64_t w210=cell210(w179, w180, w182, w183, w184, w187);
    const uint64_t w211=cell211(w197, x[27], x[0], x[1], x[29], x[28]);
    const uint64_t w212=cell212(w202, w208, w209, w210, w211);
    const uint64_t w213=cell213(w188, w198, w199, w200, w212);
    const uint64_t w214=cell214(w203, x[18], x[10], x[11], x[20], x[19]);
    const uint64_t w215=cell215(w202, w208, w209, w210, w211, w214);
    const uint64_t w216=cell216(x[12], x[18]);
    const uint64_t w217=cell217(w204, x[20], x[8], x[9], x[22], x[21]);
    const uint64_t w218=cell218(w205, x[22], x[6], x[7], x[24], x[23]);
    const uint64_t w219=cell219(w207, x[24], x[4], x[5], x[26], x[25]);
    const uint64_t w220=cell220(w190, w191, w192, w194, w195, w201);
    const uint64_t w221=cell221(x[12], x[14], x[13], x[16], x[17], x[15]);
    const uint64_t w222=cell222(w203, w204, w205, w206, w207, w221);
    const uint64_t w223=cell223(w216, w217, w218, w219, w220, w222);
    const uint64_t w224=cell224(w209, x[26], x[2], x[3], x[28], x[27]);
    const uint64_t w225=cell225(w211, x[28], x[0], x[1], x[30], x[29]);
    const uint64_t w226=cell226(w223, w224, w225);
    const uint64_t w227=cell227(w200, w212, w213, w215, w226);
    const uint64_t w228=cell228(w223, w224, w225);
    const uint64_t w229=cell229(w219, x[25], x[4], x[5], x[27], x[26]);
    const uint64_t w230=cell230(w216, w217, w218, w219, w220, w222);
    const uint64_t w231=cell231(x[12], x[15], x[17], x[16], x[14], x[13]);
    const uint64_t w232=cell232(x[12], x[19], x[13], x[18]);
    const uint64_t w233=cell233(w214, x[19], x[10], x[11], x[21], x[20]);
    const uint64_t w234=cell234(w217, x[21], x[8], x[9], x[23], x[22]);
    const uint64_t w235=cell235(w218, x[23], x[6], x[7], x[25], x[24]);
    const uint64_t w236=cell236(w203, w204, w205, w206, w207, w221);
    const uint64_t w237=cell237(w231, w232, w233, w234, w235, w236);
    const uint64_t w238=cell238(w224, x[27], x[2], x[3], x[29], x[28]);
    const uint64_t w239=cell239(w202, w208, w209, w210, w211, w214);
    const uint64_t w240=cell240(w225, x[29], x[0], x[1], x[31], x[30]);
    const uint64_t w241=cell241(w229, w230, w237, w238, w239, w240);
    const uint64_t w242=cell242(w215, w226, w227, w228, w241);
    const uint64_t w243=cell243(w229, w230, w237, w238, w239, w240);
    const uint64_t w244=cell244(x[12], x[14], x[13], x[15], x[17], x[16]);
    const uint64_t w245=cell245(x[18], x[12], x[20], x[13], x[19]);
    const uint64_t w246=cell246(x[14], x[18]);
    const uint64_t w247=cell247(w233, x[20], x[10], x[11], x[22], x[21]);
    const uint64_t w248=cell248(w234, x[22], x[8], x[9], x[24], x[23]);
    const uint64_t w249=cell249(w235, x[24], x[6], x[7], x[26], x[25]);
    const uint64_t w250=cell250(w244, w245, w246, w247, w248, w249);
    const uint64_t w251=cell251(w216, w217, w218, w219, w220, w222);
    const uint64_t w252=cell252(w231, w232, w233, w234, w235, w236);
    const uint64_t w253=cell253(w229, x[26], x[4], x[5], x[28], x[27]);
    const uint64_t w254=cell254(w238, x[28], x[2], x[3], x[30], x[29]);
    const uint64_t w255=cell255(x[0], x[30], x[31], x[1], w225, x[29]);
    const uint64_t w256=cell256(w250, w251, w252, w253, w254, w255);
    const uint64_t w257=cell257(w228, w241, w242, w243, w256);
    const uint64_t w258=cell258(w250, w251, w252, w253, w254, w255);
    const uint64_t w259=cell259(w229, w230, w237, w238, w239, w240);
    const uint64_t w260=cell260(w244, w245, w246, w247, w248, w249);
    const uint64_t w261=cell261(x[14], x[13], x[17], x[16], x[15]);
    const uint64_t w262=cell262(x[18], x[13], x[20], x[19], x[21], x[12]);
    const uint64_t w263=cell263(x[14], x[19], x[15], x[18]);
    const uint64_t w264=cell264(w247, x[21], x[10], x[11], x[23], x[22]);
    const uint64_t w265=cell265(w248, x[23], x[8], x[9], x[25], x[24]);
    const uint64_t w266=cell266(w249, x[25], x[6], x[7], x[27], x[26]);
    const uint64_t w267=cell267(w261, w262, w263, w264, w265, w266);
    const uint64_t w268=cell268(w231, w232, w233, w234, w235, w236);
    const uint64_t w269=cell269(w253, x[27], x[4], x[5], x[29], x[28]);
    const uint64_t w270=cell270(w254, x[29], x[2], x[3], x[31], x[30]);
    const uint64_t w271=cell271(w260, w267, w268, w269, w270);
    const uint64_t w272=cell272(w255, x[0], x[1], x[31], w259, w271);
    const uint64_t w273=cell273(w243, w256, w257, w258, w272);
    const uint64_t w274=cell274(w259, w271, w255, x[31], x[0], x[1]);
    const uint64_t w275=cell275(x[13], x[14], x[15], x[16], x[17]);
    const uint64_t w276=cell276(w260, w267, w268, w269, w270, w275);
    const uint64_t w277=cell277(w250, w251, w253, w254, w252, w255);
    const uint64_t w278=cell278(w266, x[26], x[6], x[7], x[28], x[27]);
    const uint64_t w279=cell279(w261, w262, w263, w264, w265, w266);
    const uint64_t w280=cell280(x[18], x[14], x[20], x[15], x[19]);
    const uint64_t w281=cell281(x[16], x[18]);
    const uint64_t w282=cell282(w262, x[20], x[12], x[13], x[22], x[21]);
    const uint64_t w283=cell283(w264, x[22], x[10], x[11], x[24], x[23]);
    const uint64_t w284=cell284(w265, x[24], x[8], x[9], x[26], x[25]);
    const uint64_t w285=cell285(w244, w245, w247, w248, w249, w246);
    const uint64_t w286=cell286(w280, w281, w282, w283, w284, w285);
    const uint64_t w287=cell287(w269, x[28], x[4], x[5], x[30], x[29]);
    const uint64_t w288=cell288(x[2], x[30], w270, x[31], x[3]);
    const uint64_t w289=cell289(w278, w279, w286, w287, w288);
    const uint64_t w290=cell290(w276, w277, w289);
    const uint64_t w291=cell291(w258, w272, w273, w274, w290);
    const uint64_t w292=cell292(w276, w277, w289);
    const uint64_t w293=cell293(w278, w279, w286, w287, w288, x[18]);
    const uint64_t w294=cell294(w280, w281, w282, w283, w284, w285);
    const uint64_t w295=cell295(w278, x[27], x[6], x[7], x[29], x[28]);
    const uint64_t w296=cell296(x[18], x[15], x[20], x[19], x[21], x[14]);
    const uint64_t w297=cell297(x[16], x[19], x[17], x[18]);
    const uint64_t w298=cell298(w282, x[21], x[12], x[13], x[23], x[22]);
    const uint64_t w299=cell299(w283, x[23], x[10], x[11], x[25], x[24]);
    const uint64_t w300=cell300(w284, x[25], x[8], x[9], x[27], x[26]);
    const uint64_t w301=cell301(w261, w262, w263, w264, w265, w266);
    const uint64_t w302=cell302(w296, w297, w298, w299, w300, w301);
    const uint64_t w303=cell303(w287, x[29], x[4], x[5], x[31], x[30]);
    const uint64_t w304=cell304(w260, w267, w268, w269, w270, w275);
    const uint64_t w305=cell305(w294, w295, w302, w303, w304);
    const uint64_t w306=cell306(w288, x[2], x[3], x[31], w293, w305);
    const uint64_t w307=cell307(w274, w290, w291, w292, w306);
    const uint64_t w308=cell308(w293, w305, w288, x[31], x[2], x[3]);
    const uint64_t w309=cell309(w295, x[28], x[6], x[7], x[30], x[29]);
    const uint64_t w310=cell310(w296, x[20], x[14], x[15], x[22], x[21]);
    const uint64_t w311=cell311(w298, x[22], x[12], x[13], x[24], x[23]);
    const uint64_t w312=cell312(w299, x[24], x[10], x[11], x[26], x[25]);
    const uint64_t w313=cell313(w300, x[26], x[8], x[9], x[28], x[27]);
    const uint64_t w314=cell314(w280, w281, w282, w283, w284, w285);
    const uint64_t w315=cell315(w296, w297, w298, w299, w300, w301);
    const uint64_t w316=cell316(w310, w311, w312, w313, w314, w315);
    const uint64_t w317=cell317(x[4], x[30], w303, x[31], x[5]);
    const uint64_t w318=cell318(w278, w288, w279, w286, w287, x[18]);
    const uint64_t w319=cell319(x[18], x[16], x[20], x[17], x[19]);
    const uint64_t w320=cell320(w294, w295, w302, w303, w304, w319);
    const uint64_t w321=cell321(w309, w316, w317, w318, w320);
    const uint64_t w322=cell322(w292, w306, w307, w308, w321);
    const uint64_t w323=cell323(x[18], x[17], x[20], x[19], x[21], x[16]);
    const uint64_t w324=cell324(w309, w316, w317, w318, w320, w323);
    const uint64_t w325=cell325(w310, w311, w312, w313, w314, w315);
    const uint64_t w326=cell326(x[18], x[19]);
    const uint64_t w327=cell327(w310, x[21], x[14], x[15], x[23], x[22]);
    const uint64_t w328=cell328(w311, x[23], x[12], x[13], x[25], x[24]);
    const uint64_t w329=cell329(w312, x[25], x[10], x[11], x[27], x[26]);
    const uint64_t w330=cell330(w313, x[27], x[8], x[9], x[29], x[28]);
    const uint64_t w331=cell331(w296, w297, w298, w299, w300, w301);
    const uint64_t w332=cell332(w326, w327, w328, w329, w330, w331);
    const uint64_t w333=cell333(w309, x[29], x[6], x[7], x[31], x[30]);
    const uint64_t w334=cell334(w317, x[5], x[31], x[4]);
    const uint64_t w335=cell335(w294, w295, w302, w303, w304, w319);
    const uint64_t w336=cell336(w325, w332, w333, w334, w335);
    const uint64_t w337=cell337(w308, w321, w322, w324, w336);
    const uint64_t w338=cell338(w323, x[20], x[16], x[17], x[22], x[21]);
    const uint64_t w339=cell339(w325, w332, w333, w334, w335, w338);
    const uint64_t w340=cell340(w310, w311, w312, w313, w314, w315);
    const uint64_t w341=cell341(w326, w327, w328, w329, w330, w331);
    const uint64_t w342=cell342(x[19], x[20], x[18]);
    const uint64_t w343=cell343(w327, x[22], x[14], x[15], x[24], x[23]);
    const uint64_t w344=cell344(w328, x[24], x[12], x[13], x[26], x[25]);
    const uint64_t w345=cell345(w329, x[26], x[10], x[11], x[28], x[27]);
    const uint64_t w346=cell346(w330, x[28], x[8], x[9], x[30], x[29]);
    const uint64_t w347=cell347(w342, w343, w344, w345, w346);
    const uint64_t w348=cell348(x[6], x[30], w333, x[31], x[7]);
    const uint64_t w349=cell349(w309, w317, w316, w318, w320, w323);
    const uint64_t w350=cell350(w340, w341, w347, w348, w349);
    const uint64_t w351=cell351(w324, w336, w337, w339, w350);
    const uint64_t w352=cell352(w338, x[21], x[16], x[17], x[23], x[22]);
    const uint64_t w353=cell353(w340, w341, w347, w348, w349, w352);
    const uint64_t w354=cell354(w325, w334, w332, w333, w335, w338);
    const uint64_t w355=cell355(w343, x[23], x[14], x[15], x[25], x[24]);
    const uint64_t w356=cell356(w344, x[25], x[12], x[13], x[27], x[26]);
    const uint64_t w357=cell357(w345, x[27], x[10], x[11], x[29], x[28]);
    const uint64_t w358=cell358(w326, w327, w328, w329, w330, w331);
    const uint64_t w359=cell359(w346, x[29], x[8], x[9], x[31], x[30]);
    const uint64_t w360=cell360(x[19], x[21], x[20], x[18]);
    const uint64_t w361=cell361(w342, w343, w344, w345, w346, w360);
    const uint64_t w362=cell362(w355, w356, w357, w358, w359, w361);
    const uint64_t w363=cell363(w348, x[7], x[6], x[31], w354, w362);
    const uint64_t w364=cell364(w339, w350, w351, w353, w363);
    const uint64_t w365=cell365(w354, w362, w348, x[31], x[7], x[6]);
    const uint64_t w366=cell366(w342, w343, w344, w345, w346, w360);
    const uint64_t w367=cell367(x[18], x[22], x[19], x[20], x[21]);
    const uint64_t w368=cell368(w352, x[22], x[16], x[17], x[24], x[23]);
    const uint64_t w369=cell369(w355, x[24], x[14], x[15], x[26], x[25]);
    const uint64_t w370=cell370(w356, x[26], x[12], x[13], x[28], x[27]);
    const uint64_t w371=cell371(w357, x[28], x[10], x[11], x[30], x[29]);
    const uint64_t w372=cell372(w367, w368, w369, w370, w371);
    const uint64_t w373=cell373(x[8], x[30], w359, x[31], x[9]);
    const uint64_t w374=cell374(w355, w356, w357, w358, w359, w361);
    const uint64_t w375=cell375(w340, w348, w341, w347, w349, w352);
    const uint64_t w376=cell376(w366, w372, w373, w374, w375);
    const uint64_t w377=cell377(w353, w363, w364, w365, w376);
    const uint64_t w378=cell378(w368, x[23], x[16], x[17], x[25], x[24]);
    const uint64_t w379=cell379(w366, w372, w373, w374, w375, w378);
    const uint64_t w380=cell380(w369, x[25], x[14], x[15], x[27], x[26]);
    const uint64_t w381=cell381(w370, x[27], x[12], x[13], x[29], x[28]);
    const uint64_t w382=cell382(w371, x[29], x[10], x[11], x[31], x[30]);
    const uint64_t w383=cell383(x[20], x[18], x[23], x[19], x[22], x[21]);
    const uint64_t w384=cell384(w367, w368, w369, w370, w371, w383);
    const uint64_t w385=cell385(w355, w356, w357, w358, w359, w361);
    const uint64_t w386=cell386(w373, x[9], x[31]);
    const uint64_t w387=cell387(w380, w381, w382, w384, w385, w386);
    const uint64_t w388=cell388(w365, w376, w377, w379, w387);
    const uint64_t w389=cell389(w366, w373, w374, w372, w375, w378);
    const uint64_t w390=cell390(x[10], x[30], w382, x[31], x[11]);
    const uint64_t w391=cell391(x[18], x[20], x[19], x[22], x[23], x[21]);
    const uint64_t w392=cell392(x[18], x[24]);
    const uint64_t w393=cell393(w378, x[24], x[16], x[17], x[26], x[25]);
    const uint64_t w394=cell394(w380, x[26], x[14], x[15], x[28], x[27]);
    const uint64_t w395=cell395(w381, x[28], x[12], x[13], x[30], x[29]);
    const uint64_t w396=cell396(w367, w368, w369, w370, w371, w383);
    const uint64_t w397=cell397(w391, w392, w393, w394, w395, w396);
    const uint64_t w398=cell398(w380, w381, w382, w384, w385, w386);
    const uint64_t w399=cell399(w390, w397, w398);
    const uint64_t w400=cell400(w379, w387, w388, w389, w399);
    const uint64_t w401=cell401(w390, w398, w397);
    const uint64_t w402=cell402(w380, w381, w382, w384, w385, w386);
    const uint64_t w403=cell403(x[18], x[21], x[23], x[22], x[20], x[19]);
    const uint64_t w404=cell404(x[18], x[25], x[19], x[24]);
    const uint64_t w405=cell405(w393, x[25], x[16], x[17], x[27], x[26]);
    const uint64_t w406=cell406(w394, x[27], x[14], x[15], x[29], x[28]);
    const uint64_t w407=cell407(w395, x[29], x[12], x[13], x[31], x[30]);
    const uint64_t w408=cell408(w391, w392, w393, w394, w395, w396);
    const uint64_t w409=cell409(w403, w404, w405, w406, w407, w408);
    const uint64_t w410=cell410(w390, x[10], x[11], x[31], w402, w409);
    const uint64_t w411=cell411(w389, w399, w400, w401, w410);
    const uint64_t w412=cell412(w402, w409, w390, x[31], x[10], x[11]);
    const uint64_t w413=cell413(x[18], x[20], x[19], x[21], x[23], x[22]);
    const uint64_t w414=cell414(x[24], x[18], x[26], x[19], x[25]);
    const uint64_t w415=cell415(x[20], x[24]);
    const uint64_t w416=cell416(w405, x[26], x[16], x[17], x[28], x[27]);
    const uint64_t w417=cell417(w406, x[28], x[14], x[15], x[30], x[29]);
    const uint64_t w418=cell418(x[12], x[30], w407, x[31], x[13]);
    const uint64_t w419=cell419(w413, w414, w415, w416, w417, w418);
    const uint64_t w420=cell420(w391, w392, w393, w394, w395, w396);
    const uint64_t w421=cell421(w403, w404, w405, w406, w407, w408);
    const uint64_t w422=cell422(w419, w420, w421);
    const uint64_t w423=cell423(w401, w410, w411, w412, w422);
    const uint64_t w424=cell424(w419, w421, w420);
    const uint64_t w425=cell425(w413, w414, w415, w416, w417, w418);
    const uint64_t w426=cell426(x[20], x[19], x[23], x[22], x[21]);
    const uint64_t w427=cell427(x[24], x[19], x[26], x[25], x[27], x[18]);
    const uint64_t w428=cell428(x[20], x[25], x[21], x[24]);
    const uint64_t w429=cell429(w416, x[27], x[16], x[17], x[29], x[28]);
    const uint64_t w430=cell430(w417, x[29], x[14], x[15], x[31], x[30]);
    const uint64_t w431=cell431(w418, x[13], x[31]);
    const uint64_t w432=cell432(w426, w427, w428, w429, w430, w431);
    const uint64_t w433=cell433(w403, w404, w405, w406, w407, w408);
    const uint64_t w434=cell434(w425, w432, w433);
    const uint64_t w435=cell435(w412, w422, w423, w424, w434);
    const uint64_t w436=cell436(w425, w432, w433);
    const uint64_t w437=cell437(w413, w414, w416, w417, w415, w418);
    const uint64_t w438=cell438(x[19], x[20], x[21], x[22], x[23]);
    const uint64_t w439=cell439(x[24], x[20], x[26], x[21], x[25]);
    const uint64_t w440=cell440(x[22], x[24]);
    const uint64_t w441=cell441(w427, x[26], x[18], x[19], x[28], x[27]);
    const uint64_t w442=cell442(w429, x[28], x[16], x[17], x[30], x[29]);
    const uint64_t w443=cell443(x[14], x[30], w430, x[31], x[15]);
    const uint64_t w444=cell444(w438, w439, w440, w441, w442, w443);
    const uint64_t w445=cell445(w426, w427, w428, w429, w430, w431);
    const uint64_t w446=cell446(w437, w444, w445);
    const uint64_t w447=cell447(w424, w434, w435, w436, w446);
    const uint64_t w448=cell448(w437, w445, w444);
    const uint64_t w449=cell449(w438, w439, w440, w441, w442, w443);
    const uint64_t w450=cell450(w426, w427, w428, w429, w430, w431);
    const uint64_t w451=cell451(x[24], x[21], x[26], x[25], x[27], x[20]);
    const uint64_t w452=cell452(x[22], x[25], x[23], x[24]);
    const uint64_t w453=cell453(w441, x[27], x[18], x[19], x[29], x[28]);
    const uint64_t w454=cell454(w442, x[29], x[16], x[17], x[31], x[30]);
    const uint64_t w455=cell455(w443, x[15], x[31]);
    const uint64_t w456=cell456(x[24], w451, w452, w453, w454, w455);
    const uint64_t w457=cell457(w449, w450, w456);
    const uint64_t w458=cell458(w436, w446, w447, w448, w457);
    const uint64_t w459=cell459(w449, w450, w456);
    const uint64_t w460=cell460(x[24], x[22], x[26], x[23], x[25]);
    const uint64_t w461=cell461(w451, x[26], x[20], x[21], x[28], x[27]);
    const uint64_t w462=cell462(w453, x[28], x[18], x[19], x[30], x[29]);
    const uint64_t w463=cell463(x[16], x[30], w454, x[31], x[17]);
    const uint64_t w464=cell464(w438, w439, w441, w442, w440, w443);
    const uint64_t w465=cell465(x[24], w451, w452, w453, w454, w455);
    const uint64_t w466=cell466(w460, w461, w462, w463, w464, w465);
    const uint64_t w467=cell467(w448, w457, w458, w459, w466);
    const uint64_t w468=cell468(w460, w461, w462, w463, w464, w465);
    const uint64_t w469=cell469(x[24], x[23], x[26], x[25], x[27], x[22]);
    const uint64_t w470=cell470(x[24], x[25]);
    const uint64_t w471=cell471(w461, x[27], x[20], x[21], x[29], x[28]);
    const uint64_t w472=cell472(w462, x[29], x[18], x[19], x[31], x[30]);
    const uint64_t w473=cell473(w463, x[17], x[31]);
    const uint64_t w474=cell474(x[24], w451, w452, w453, w454, w455);
    const uint64_t w475=cell475(w469, w470, w471, w472, w473, w474);
    const uint64_t w476=cell476(w459, w466, w467, w468, w475);
    const uint64_t w477=cell477(w469, w470, w471, w472, w473, w474);
    const uint64_t w478=cell478(x[25], x[26], x[24]);
    const uint64_t w479=cell479(w469, x[26], x[22], x[23], x[28], x[27]);
    const uint64_t w480=cell480(w471, x[28], x[20], x[21], x[30], x[29]);
    const uint64_t w481=cell481(x[18], x[30], w472, x[31], x[19]);
    const uint64_t w482=cell482(w460, w461, w462, w464, w465, w463);
    const uint64_t w483=cell483(w478, w479, w480, w481, w482);
    const uint64_t w484=cell484(w468, w475, w476, w477, w483);
    const uint64_t w485=cell485(w479, x[27], x[22], x[23], x[29], x[28]);
    const uint64_t w486=cell486(w480, x[29], x[20], x[21], x[31], x[30]);
    const uint64_t w487=cell487(w481, x[19], x[31]);
    const uint64_t w488=cell488(w469, w470, w471, w472, w474, w473);
    const uint64_t w489=cell489(x[25], x[27], x[26], x[24]);
    const uint64_t w490=cell490(w478, w479, w480, w481, w482, w489);
    const uint64_t w491=cell491(w485, w486, w487, w488, w490);
    const uint64_t w492=cell492(w477, w483, w491, w468, w475, w476);
    const uint64_t w493=cell493(w485, x[28], x[22], x[23], x[30], x[29]);
    const uint64_t w494=cell494(x[20], x[30], w486, x[31], x[21]);
    const uint64_t w495=cell495(w478, w481, w479, w480, w482, w489);
    const uint64_t w496=cell496(x[24], x[28], x[25], x[26], x[27]);
    const uint64_t w497=cell497(w485, w486, w487, w488, w490, w496);
    const uint64_t w498=cell498(w491, w492, w493, w494, w495, w497);
    const uint64_t w499=cell499(x[26], x[24], x[29], x[25], x[28], x[27]);
    const uint64_t w500=cell500(w493, x[29], x[22], x[23], x[31], x[30]);
    const uint64_t w501=cell501(w494, x[21], x[31]);
    const uint64_t w502=cell502(w485, w487, w486, w488, w490, w496);
    const uint64_t w503=cell503(w493, w494, w495);
    const uint64_t w504=cell504(w499, w500, w501, w502, w503);
    const uint64_t w505=cell505(w497, w498, w493, w494, w495, w504);
    const uint64_t w506=cell506(x[22], x[30], w500, x[31], x[23]);
    const uint64_t w507=cell507(x[24], x[26], x[25], x[28], x[29], x[27]);
    const uint64_t w508=cell508(w499, w500, w501, w502, w503, w507);
    const uint64_t w509=cell509(w504, w505, x[24], x[30], w506, w508);
    const uint64_t w510=cell510(x[24], x[27], x[29], x[28], x[26], x[25]);
    const uint64_t w511=cell511(x[24], x[31], x[25], x[30]);
    const uint64_t w512=cell512(w506, x[23], x[31]);
    const uint64_t w513=cell513(w499, w501, w500, w502, w503, w507);
    const uint64_t w514=cell514(w506, w508, x[24], x[30]);
    const uint64_t w515=cell515(w510, w511, w512, w513, w514);
    const uint64_t w516=cell516(w509, x[24], x[30], w506, w508, w515);
    const uint64_t w517=cell517(x[24], x[26], x[25], x[27], x[29], x[28]);
    const uint64_t w518=cell518(w510, w511, w512, w513, w514, w517);
    const uint64_t w519=cell519(x[24], x[25], x[31], x[30], x[26], w518);
    const uint64_t w520=cell520(w515, w516, w519);
    const uint64_t w521=cell521(x[26], x[25], x[29], x[28], x[27]);
    const uint64_t w522=cell522(x[24], x[25], x[31], x[30]);
    const uint64_t w523=cell523(x[26], x[31], x[27], x[30]);
    const uint64_t w524=cell524(w510, w512, w511, w513, w514, w517);
    const uint64_t w525=cell525(x[24], x[26], w518, x[30], x[31], x[25]);
    const uint64_t w526=cell526(w521, w522, w523, w524, w525);
    const uint64_t w527=cell527(w519, w526, w515, w516);
    const uint64_t w528=cell528(x[25], x[26], x[27], x[28], x[29]);
    const uint64_t w529=cell529(w521, w522, w523, w524, w525, w528);
    const uint64_t w530=cell530(x[26], x[27], x[31], x[30], x[28], w529);
    const uint64_t w531=cell531(w526, w530, w519, w520);
    const uint64_t w532=cell532(x[26], x[27], x[31], x[30]);
    const uint64_t w533=cell533(x[28], x[31], x[29], x[30]);
    const uint64_t w534=cell534(w521, w522, w523, w524, w525, w528);
    const uint64_t w535=cell535(x[26], x[28], w529, x[30], x[31], x[27]);
    const uint64_t w536=cell536(x[30], w532, w533, w534, w535);
    const uint64_t w537=cell537(w530, w536, w526, w527);
    const uint64_t w538=cell538(x[30], x[28], x[31], x[29]);
    const uint64_t w539=cell539(x[30], w532, w533, w534, w535, w538);
    const uint64_t w540=cell540(w536, w539, w530, w531);
    const uint64_t w541=cell541(x[30], w532, w533, w534, w535, w538);
    const uint64_t w542=cell542(x[28], x[29], x[30], x[31], w541);
    const uint64_t w543=cell543(w539, w542, w536, w537);
    const uint64_t w544=cell544(x[28], x[29], x[31], x[30], w541, w543);
    y[0]=x[0];
    y[1]=UINT64_C(0);
    y[2]=w0;
    y[3]=w1;
    y[4]=w2;
    y[5]=w3;
    y[6]=w4;
    y[7]=w6;
    y[8]=w9;
    y[9]=w13;
    y[10]=w18;
    y[11]=w24;
    y[12]=w29;
    y[13]=w36;
    y[14]=w42;
    y[15]=w50;
    y[16]=w57;
    y[17]=w65;
    y[18]=w72;
    y[19]=w81;
    y[20]=w89;
    y[21]=w99;
    y[22]=w110;
    y[23]=w123;
    y[24]=w135;
    y[25]=w146;
    y[26]=w159;
    y[27]=w172;
    y[28]=w186;
    y[29]=w199;
    y[30]=w213;
    y[31]=w227;
    y[32]=w242;
    y[33]=w257;
    y[34]=w273;
    y[35]=w291;
    y[36]=w307;
    y[37]=w322;
    y[38]=w337;
    y[39]=w351;
    y[40]=w364;
    y[41]=w377;
    y[42]=w388;
    y[43]=w400;
    y[44]=w411;
    y[45]=w423;
    y[46]=w435;
    y[47]=w447;
    y[48]=w458;
    y[49]=w467;
    y[50]=w476;
    y[51]=w484;
    y[52]=w492;
    y[53]=w498;
    y[54]=w505;
    y[55]=w509;
    y[56]=w516;
    y[57]=w520;
    y[58]=w527;
    y[59]=w531;
    y[60]=w537;
    y[61]=w540;
    y[62]=w543;
    y[63]=w544;
}
