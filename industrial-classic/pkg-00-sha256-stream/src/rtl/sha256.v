// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
`default_nettype none
// SHA-256 streaming interface. Synchronous, active-high reset starts a stream.
// On each rising edge with ready=1, assert valid to transfer one byte or
// finish to end the stream. While ready=0, both inputs are ignored.
// Simultaneous valid and finish, or excess length, raises error.
// done and error remain asserted until reset. digest[255:248] is byte zero.
module sha256_stream (
    input wire clk,
    input wire rst,
    input wire valid,
    input wire [7:0] byte_in,
    input wire finish,
    output wire ready,
    output wire done,
    output reg [255:0] digest,
    output wire error
);
    localparam [2:0] RECEIVE=3'd0, PAD=3'd1, INIT=3'd2, ROUND=3'd3,
                     COMMIT=3'd4, DONE=3'd5, ERROR=3'd6;
    reg [2:0] phase;
    reg [60:0] length_bytes;
    reg [5:0] used, step;
    reg ending, last_block;
    reg [511:0] window;
    reg [31:0] a, b, c, d, e, f, g, h;

    assign ready = phase == RECEIVE;
    assign done = phase == DONE;
    assign error = phase == ERROR;

    function [31:0] constant_at;
        input [5:0] index;
        begin
            case (index)
                6'd0: constant_at = 32'h428a2f98;
                6'd1: constant_at = 32'h71374491;
                6'd2: constant_at = 32'hb5c0fbcf;
                6'd3: constant_at = 32'he9b5dba5;
                6'd4: constant_at = 32'h3956c25b;
                6'd5: constant_at = 32'h59f111f1;
                6'd6: constant_at = 32'h923f82a4;
                6'd7: constant_at = 32'hab1c5ed5;
                6'd8: constant_at = 32'hd807aa98;
                6'd9: constant_at = 32'h12835b01;
                6'd10: constant_at = 32'h243185be;
                6'd11: constant_at = 32'h550c7dc3;
                6'd12: constant_at = 32'h72be5d74;
                6'd13: constant_at = 32'h80deb1fe;
                6'd14: constant_at = 32'h9bdc06a7;
                6'd15: constant_at = 32'hc19bf174;
                6'd16: constant_at = 32'he49b69c1;
                6'd17: constant_at = 32'hefbe4786;
                6'd18: constant_at = 32'h0fc19dc6;
                6'd19: constant_at = 32'h240ca1cc;
                6'd20: constant_at = 32'h2de92c6f;
                6'd21: constant_at = 32'h4a7484aa;
                6'd22: constant_at = 32'h5cb0a9dc;
                6'd23: constant_at = 32'h76f988da;
                6'd24: constant_at = 32'h983e5152;
                6'd25: constant_at = 32'ha831c66d;
                6'd26: constant_at = 32'hb00327c8;
                6'd27: constant_at = 32'hbf597fc7;
                6'd28: constant_at = 32'hc6e00bf3;
                6'd29: constant_at = 32'hd5a79147;
                6'd30: constant_at = 32'h06ca6351;
                6'd31: constant_at = 32'h14292967;
                6'd32: constant_at = 32'h27b70a85;
                6'd33: constant_at = 32'h2e1b2138;
                6'd34: constant_at = 32'h4d2c6dfc;
                6'd35: constant_at = 32'h53380d13;
                6'd36: constant_at = 32'h650a7354;
                6'd37: constant_at = 32'h766a0abb;
                6'd38: constant_at = 32'h81c2c92e;
                6'd39: constant_at = 32'h92722c85;
                6'd40: constant_at = 32'ha2bfe8a1;
                6'd41: constant_at = 32'ha81a664b;
                6'd42: constant_at = 32'hc24b8b70;
                6'd43: constant_at = 32'hc76c51a3;
                6'd44: constant_at = 32'hd192e819;
                6'd45: constant_at = 32'hd6990624;
                6'd46: constant_at = 32'hf40e3585;
                6'd47: constant_at = 32'h106aa070;
                6'd48: constant_at = 32'h19a4c116;
                6'd49: constant_at = 32'h1e376c08;
                6'd50: constant_at = 32'h2748774c;
                6'd51: constant_at = 32'h34b0bcb5;
                6'd52: constant_at = 32'h391c0cb3;
                6'd53: constant_at = 32'h4ed8aa4a;
                6'd54: constant_at = 32'h5b9cca4f;
                6'd55: constant_at = 32'h682e6ff3;
                6'd56: constant_at = 32'h748f82ee;
                6'd57: constant_at = 32'h78a5636f;
                6'd58: constant_at = 32'h84c87814;
                6'd59: constant_at = 32'h8cc70208;
                6'd60: constant_at = 32'h90befffa;
                6'd61: constant_at = 32'ha4506ceb;
                6'd62: constant_at = 32'hbef9a3f7;
                6'd63: constant_at = 32'hc67178f2;
                default: constant_at = 32'd0;
            endcase
        end
    endfunction

    wire [31:0] w0 = window[511:480];
    wire [31:0] w1 = window[479:448];
    wire [31:0] w9 = window[223:192];
    wire [31:0] w14 = window[63:32];
    wire [31:0] s0 = {w1[6:0],w1[31:7]} ^ {w1[17:0],w1[31:18]} ^ (w1 >> 3);
    wire [31:0] s1 = {w14[16:0],w14[31:17]} ^ {w14[18:0],w14[31:19]} ^ (w14 >> 10);
    wire [31:0] expanded = w0 + s0 + w9 + s1;
    wire [31:0] upper = {e[5:0],e[31:6]} ^ {e[10:0],e[31:11]} ^ {e[24:0],e[31:25]};
    wire [31:0] lower = {a[1:0],a[31:2]} ^ {a[12:0],a[31:13]} ^ {a[21:0],a[31:22]};
    wire [31:0] choose = (e & f) ^ (~e & g);
    wire [31:0] majority = (a & b) ^ (a & c) ^ (b & c);
    wire [31:0] first = h + upper + choose + constant_at(step) + w0;
    wire [31:0] second = lower + majority;

    always @(posedge clk) begin
        if (rst) begin
            phase <= RECEIVE;
            length_bytes <= 0;
            used <= 0;
            ending <= 0;
            last_block <= 0;
            step <= 0;
            window <= 0;
            {a,b,c,d,e,f,g,h} <= 0;
            digest <= 256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
        end else begin
            case (phase)
                RECEIVE: begin
                    if (valid && (finish || (&length_bytes))) begin
                        phase <= ERROR;
                    end else if (valid || finish) begin
                        window <= {window[503:0], finish ? 8'h80 : byte_in};
                        used <= used + 6'd1;
                        if (finish) ending <= 1;
                        else length_bytes <= length_bytes + 61'd1;
                        if (used == 63) phase <= INIT;
                        else if (finish) phase <= PAD;
                    end
                end
                PAD: begin
                    if (used == 56) begin
                        window <= {window[447:0], length_bytes, 3'd0};
                        last_block <= 1;
                        phase <= INIT;
                    end else begin
                        window <= {window[503:0], 8'd0};
                        used <= used + 6'd1;
                        if (used == 63) phase <= INIT;
                    end
                end
                INIT: begin
                    {a,b,c,d,e,f,g,h} <= digest;
                    step <= 0;
                    phase <= ROUND;
                end
                ROUND: begin
                    window <= {window[479:0], expanded};
                    {a,b,c,d} <= {first + second, a, b, c};
                    {e,f,g,h} <= {d + first, e, f, g};
                    step <= step + 6'd1;
                    if (step == 63) phase <= COMMIT;
                end
                COMMIT: begin
                    digest[255:224] <= digest[255:224] + a;
                    digest[223:192] <= digest[223:192] + b;
                    digest[191:160] <= digest[191:160] + c;
                    digest[159:128] <= digest[159:128] + d;
                    digest[127:96] <= digest[127:96] + e;
                    digest[95:64] <= digest[95:64] + f;
                    digest[63:32] <= digest[63:32] + g;
                    digest[31:0] <= digest[31:0] + h;
                    if (last_block) phase <= DONE;
                    else if (ending) phase <= PAD;
                    else phase <= RECEIVE;
                end
                DONE: phase <= DONE;
                default: phase <= ERROR;
            endcase
        end
    end
endmodule
`default_nettype wire
