// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
// Unsigned two-state combinational data path. Register y externally.
// a is the previous code, b the target, c enables rise and d enables fall.
module copull_word(input wire [31:0] a, b, c, d, output wire [31:0] y);
    wire [31:0] rising = (|c) ? a + 32'd1 : a;
    wire [31:0] falling = (|d) ? a - 32'd1 : a;
    assign y = b > a ? rising : b < a ? falling : a;
endmodule
