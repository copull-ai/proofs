// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
`default_nettype none
// Request mismatch = 1 to search for a word that differs from the specification.
module miter(
    input wire [31:0] a,
    input wire [31:0] b,
    input wire [31:0] x,
    input wire [31:0] y,
    input wire clear,
    output wire mismatch
);
    wire [31:0] mask, picked, erased, next_word;
    wordguard dut(.a(a), .b(b), .x(x), .y(y), .clear(clear),
                  .equal_mask(mask), .selected(picked), .erased(erased), .next_word(next_word));
    wire [31:0] want_mask = (a == b) ? 32'hffffffff : 32'd0;
`ifdef NEGATIVE_TEST
    wire [31:0] want_pick = (a == b) ? y : x;
`else
    wire [31:0] want_pick = (a == b) ? x : y;
`endif
    wire [31:0] want_next = clear ? 32'd0 : want_pick;
    assign mismatch = (mask != want_mask) || (picked != want_pick) ||
                      (erased != 32'd0) || (next_word != want_next);
endmodule
`default_nettype wire
