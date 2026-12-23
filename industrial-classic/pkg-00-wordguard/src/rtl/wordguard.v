// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
`default_nettype none
// Combinational word operation. The receiving register and its enable are external.
module wordguard(
    input  wire [31:0] a,
    input  wire [31:0] b,
    input  wire [31:0] x,
    input  wire [31:0] y,
    input  wire        clear,
    output wire [31:0] equal_mask,
    output wire [31:0] selected,
    output wire [31:0] erased,
    output wire [31:0] next_word
);
    wire different;
    assign different = |(a ^ b);
    assign equal_mask = {32{~different}};
    assign selected = y ^ ((x ^ y) & equal_mask);
    assign erased = 32'd0;
    assign next_word = clear ? erased : selected;
endmodule
`default_nettype wire
