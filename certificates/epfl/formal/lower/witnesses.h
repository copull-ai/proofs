/* SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull | https://copull.ai
 * https://github.com/copull-ai/proofs
 * Columns 0..24 are the control outputs excluding sign.
 * Columns 25..29 are the five other certified output cones.
 */

static uint8_t column(unsigned which, const uint8_t *x)
{
    switch (which) {
    case 0u: /* ctrl, sel_reg_dst[0] */
        return l_Limits_controlCell0(
            x[0], x[1], x[2], x[3], x[4]);
    case 1u: /* ctrl, sel_reg_dst[1] */
        return l_Limits_controlCell1(
            x[0], x[1], x[2], x[3], x[4]);
    case 2u: /* ctrl, sel_alu_opB[0] */
        return l_Limits_controlCell2(
            x[0], x[1], x[2], x[3], x[4]);
    case 3u: /* ctrl, sel_alu_opB[1] */
        return l_Limits_controlCell3(
            x[0], x[1], x[2], x[3], x[4]);
    case 4u: /* ctrl, alu_op[0] */
        return l_Limits_controlCell4(
            x[0], x[1], x[2], x[3], x[4], x[5], x[6]);
    case 5u: /* ctrl, alu_op[1] */
        return l_Limits_controlCell5(
            x[1], x[2], x[3], x[4], x[6]);
    case 6u: /* ctrl, alu_op[2] */
        return l_Limits_controlCell6(
            x[0], x[1], x[2], x[3], x[4]);
    case 7u: /* ctrl, alu_op_ext[0] */
        return l_Limits_controlCell7(
            x[0], x[1], x[2], x[3], x[4]);
    case 8u: /* ctrl, alu_op_ext[1] */
        return l_Limits_controlCell8(
            x[0], x[1], x[2], x[3], x[4]);
    case 9u: /* ctrl, alu_op_ext[2] */
        return l_Limits_controlCell9(
            x[0], x[1], x[2], x[3], x[4]);
    case 10u: /* ctrl, alu_op_ext[3] */
        return l_Limits_controlCell10(
            x[0], x[1], x[2], x[3], x[4]);
    case 11u: /* ctrl, halt */
        return l_Limits_controlCell11(
            x[0], x[1], x[2], x[3], x[4]);
    case 12u: /* ctrl, reg_write */
        return l_Limits_controlCell12(
            x[0], x[1], x[2], x[3], x[4]);
    case 13u: /* ctrl, sel_pc_opA */
        return l_Limits_controlCell13(
            x[0], x[2], x[3], x[4]);
    case 14u: /* ctrl, sel_pc_opB */
        return l_Limits_controlCell14(
            x[0], x[2], x[3], x[4]);
    case 15u: /* ctrl, beqz */
        return l_Limits_controlCell15(
            x[0], x[1], x[2], x[3], x[4]);
    case 16u: /* ctrl, bnez */
        return l_Limits_controlCell16(
            x[0], x[1], x[2], x[3], x[4]);
    case 17u: /* ctrl, bgez */
        return l_Limits_controlCell17(
            x[0], x[1], x[2], x[3], x[4]);
    case 18u: /* ctrl, bltz */
        return l_Limits_controlCell18(
            x[0], x[1], x[2], x[3], x[4]);
    case 19u: /* ctrl, jump */
        return l_Limits_controlCell19(
            x[2], x[3], x[4]);
    case 20u: /* ctrl, Cin */
        return l_Limits_controlCell20(
            x[0], x[1], x[2], x[3], x[4], x[5]);
    case 21u: /* ctrl, invA */
        return l_Limits_controlCell21(
            x[0], x[1], x[2], x[3], x[4], x[5], x[6]);
    case 22u: /* ctrl, invB */
        return l_Limits_controlCell22(
            x[0], x[1], x[2], x[3], x[4], x[5], x[6]);
    case 23u: /* ctrl, mem_write */
        return l_Limits_controlCell23(
            x[0], x[1], x[2], x[3], x[4]);
    case 24u: /* ctrl, sel_wb */
        return l_Limits_controlCell24(
            x[0], x[1], x[2], x[3], x[4]);
    case 25u: /* dec, selectp1[0] */
        return l_Limits_decoderCell(
            x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]);
    case 26u: /* cavlc, coeff_token[5] */
        return l_Limits_tokenCell(
            x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]);
    case 27u: /* int2float, E[2] */
        return l_Limits_exponentCell(
            x[2], x[3], x[4], x[5], x[6], x[7], x[8], x[9], x[10]);
    case 28u: /* i2c, po131 */
        return l_Limits_controllerCell(
            x[3], x[4], x[7], x[9], x[12], x[54], x[129]);
    case 29u: /* router, outport[2] */
        return l_Limits_routeCell(
            x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8], x[9],
            x[10], x[11], x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19],
            x[20], x[21], x[22], x[23], x[24], x[25], x[26], x[27], x[28], x[29],
            x[30], x[31], x[32], x[33], x[34], x[35], x[36], x[37], x[38], x[39],
            x[40], x[41], x[42], x[43], x[44], x[45], x[46], x[47], x[48], x[49],
            x[50], x[51], x[52], x[53], x[54], x[55], x[56], x[57], x[58], x[59]);
    default: return 2u;
    }
}

static const struct witness tests[] = {
    {21u, 0u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {21u, 1u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {21u, 2u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {21u, 3u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {21u, 4u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {21u, 5u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {21u, 6u, {UINT64_C(0x000000000000003b), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 0u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 1u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 2u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 3u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 4u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 5u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 6u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {25u, 7u, {UINT64_C(0x0000000000000080), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 0u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 1u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 2u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 3u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 4u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 5u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 6u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {26u, 7u, {UINT64_C(0x0000000000000070), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 2u, {UINT64_C(0x000000000000007c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 3u, {UINT64_C(0x000000000000007c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 4u, {UINT64_C(0x000000000000007c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 5u, {UINT64_C(0x000000000000007c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 6u, {UINT64_C(0x000000000000003c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 7u, {UINT64_C(0x000000000000003c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 8u, {UINT64_C(0x000000000000003c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 9u, {UINT64_C(0x000000000000003c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {27u, 10u, {UINT64_C(0x000000000000003c), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 3u, {UINT64_C(0x0040000000000010), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 4u, {UINT64_C(0x0040000000000000), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 7u, {UINT64_C(0x0040000000000000), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 9u, {UINT64_C(0x0040000000000000), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 12u, {UINT64_C(0x0040000000000000), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 54u, {UINT64_C(0x0040000000000010), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {28u, 129u, {UINT64_C(0x0040000000000010), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 0u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 1u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 2u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 3u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 4u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 5u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 6u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 7u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 8u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 9u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 10u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 11u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 12u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 13u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 14u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 15u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 16u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 17u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 18u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 19u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 20u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 21u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 22u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 23u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 24u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 25u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 26u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 27u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 28u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 29u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 30u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 31u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 32u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 33u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 34u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 35u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 36u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 37u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 38u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 39u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 40u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 41u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 42u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 43u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 44u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 45u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 46u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 47u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 48u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 49u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 50u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 51u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 52u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 53u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 54u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 55u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 56u, {UINT64_C(0x0ee6b2803b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 57u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 58u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
    {29u, 59u, {UINT64_C(0x0ee6b2807b9ac9ff), UINT64_C(0x0000000000000000), UINT64_C(0x0000000000000000)}},
};
