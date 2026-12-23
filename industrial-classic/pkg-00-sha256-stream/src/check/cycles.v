// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
`default_nettype none
module cycles;
reg clk=0,rst=1,valid=0,finish=0;
reg [7:0] byte_in=0;
wire ready,done,error;
wire [255:0] digest;
integer i,j,n,t,blocks,sent;
sha256_stream dut(clk,rst,valid,byte_in,finish,ready,done,digest,error);
always #1 clk=~clk;
initial begin #5000000;$fatal;end
initial begin
  for(j=0;j<=197;j=j+1)begin
    n=(j<196)?j:(j==196?511:4096);
    rst=1;valid=0;finish=0;
    @(negedge clk);rst=0;
    i=0;t=0;sent=0;
    blocks=(n+72)/64;
    while(!done)begin
      if(error||t>=130*blocks)$fatal;
      valid=ready&&(i<n);
      finish=ready&&(i==n);
      if(valid)begin
        byte_in=17+73*i;
        i=i+1;
      end
      if(finish)sent=sent+1;
      @(negedge clk);t=t+1;
    end
    if(i!=n||sent!=1||error||t!=(130*blocks-7))$fatal;
    $display("%0d %0d %064h",n,t,digest);
  end
  $finish;
end
endmodule
