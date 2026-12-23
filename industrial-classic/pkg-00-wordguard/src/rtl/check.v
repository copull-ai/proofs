// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
`default_nettype none
module check;
    reg [31:0] a, b, x, y;
    reg clear;
    wire [31:0] mask, picked, erased, next_word;
    integer file, count;
    wordguard dut(.a(a), .b(b), .x(x), .y(y), .clear(clear),
                  .equal_mask(mask), .selected(picked), .erased(erased), .next_word(next_word));
    initial begin
        file = $fopen("vectors.txt", "r");
        if (!file) $fatal(1, "Cannot open the input file");
        count = $fscanf(file, "%h %h %h %h", a, b, x, y);
        while (count == 4) begin
            clear = 1'b0;
            #1;
            if (next_word !== picked) $fatal(1, "Selection mismatch");
            $display("%08x %08x %08x", mask, picked, erased);
            clear = 1'b1;
            #1;
            if (next_word !== 32'b0) $fatal(1, "Clear mismatch");
            count = $fscanf(file, "%h %h %h %h", a, b, x, y);
        end
        if (!$feof(file)) $fatal(1, "Malformed input");
        $fclose(file);
    end
endmodule
`default_nettype wire
