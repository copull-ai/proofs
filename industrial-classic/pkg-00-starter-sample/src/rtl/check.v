// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
module check;
    reg [31:0] a, b, c, d, previous, code;
    wire [31:0] y;
    integer file, count, reset_row, seen;
    copull_word dut(.a(a), .b(b), .c(c), .d(d), .y(y));
    initial begin
        file = $fopen("input.txt", "r");
        if (!file) $fatal(1, "missing vectors");
        seen = 0;
        count = $fscanf(file, "%d %h %h %h %h", reset_row, previous, b, c, d);
        while (count == 5) begin
            if (reset_row == 1) a = previous;
            else begin
                if (reset_row != 0 || !seen || previous !== code)
                    $fatal(1, "bad feedback");
                a = code;
            end
            #1;
            if ((^y) === 1'bx) $fatal(1, "unknown output");
            code = y;
            seen = 1;
            $display("%08x", code);
            count = $fscanf(file, "%d %h %h %h %h", reset_row, previous, b, c, d);
        end
        if (!seen || !$feof(file)) $fatal(1, "invalid vectors");
        $fclose(file);
        $finish(0);
    end
endmodule
