// Exercise the controller's alignment search without a PHY or DRAM model.
// Run from the repository root:
// $ verilator --binary --public-flat-rw --timing -Wno-PINMISSING -Wno-fatal --top last_beat \
//     rtl/ddr3_controller.v testbench/last_beat.sv && obj_dir/Vlast_beat
`timescale 1ns/1ps
module last_beat;
    bit clk = 0;
    int failures = 0;
    ddr3_controller #(.LANES(8)) dut (.i_controller_clk(clk), .i_rst_n(1'b1));

    task automatic tick;
        #5 clk = 1;
        #5 clk = 0;
    endtask

    task automatic check(input logic [63:0] beats, input logic [6:0] expected);
        // Enter the search with lane zero's eight bytes in a captured BL8 read.
        dut.lane = 0;
        dut.state_calibrate = dut.CHECK_STARTING_DATA;
        dut.start_index_check = 0;
        dut.prep_done = 0;
        dut.lane_write_dq_late = 0;
        dut.data_start_index[0] = 0;
        dut.write_pattern = 128'h80dbcfd275f12c3d_9177298cd0ad51c1;
        dut.read_data_store = 0;
        for (int i = 0; i < 8; i++)
            dut.read_data_store[64*i +: 8] = beats[8*i +: 8];
        repeat (32) begin
            tick();
            if (dut.state_calibrate != dut.CHECK_STARTING_DATA) break;
        end
        if (dut.state_calibrate != dut.ISSUE_WRITE_1 ||
            !dut.lane_write_dq_late[0] || dut.data_start_index[0] != expected) begin
            failures++;
            $display("read=%h state=%d index=%d expected=%d", beats,
                   dut.state_calibrate, dut.data_start_index[0], expected);
        end
    endtask

    initial begin
        check(64'h0000000000000000, 1);
        check(64'hc200000000000000, 1);
        check(64'hc100d0ad51c10000, 48);
        check(64'hc100000000000000, 8);
        check(64'hc19177298cd0ad51, 8);
        // A second miss on the same lane must still request recalibration.
        dut.state_calibrate = dut.CHECK_STARTING_DATA;
        dut.start_index_check = 0;
        dut.prep_done = 0;
        repeat (32) begin
            tick();
            if (dut.reset_from_calibrate) break;
        end
        if (!dut.reset_from_calibrate) $fatal(1, "missing reset after failed retry");
        if (failures != 0) $fatal(1, "%0d wrong retries", failures);
        $display("PASS");
        $finish;
    end
endmodule
