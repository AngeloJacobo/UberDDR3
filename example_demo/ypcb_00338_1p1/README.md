# YPCB-00338-1P1 (XC7K480T-2) DDR3 Example

Open-toolchain (`yosys`, `nextpnr-xilinx`, `fasm2frames`, `xc7frames2bit`) BIST demo for Channel 0 of the **YPCB-00338-1P1** (`XC7K480T-2FFG1156I`, HR banks, `ODELAY_SUPPORTED=0`).

## Usage

By default, `make` builds the full 64-bit Channel 0 configuration (`BYTE_LANES=8`, 2 GiB) at **DDR3-667** (`83.333 MHz` controller clock, `333.333 MHz` DDR3 clock):

```sh
# Default: 8 byte lanes (64-bit, 2 GiB), DDR3-667
make

# Single-lane smoke test (matches the original demo footprint)
make BYTE_LANES=1

# Higher data rates (see Notes below before targeting 800 / 1066 MT/s)
make DDR3_SPEED=800
make DDR3_SPEED=1066
```

Supported `DDR3_SPEED` values:

| `DDR3_SPEED` | `VCO_MULT` (50 MHz in) | `controller_clk` | `ddr3_clk` | `ref_clk` |
| --- | --- | --- | --- | --- |
| `667` (default) | `20` (1000 MHz) | `83.333 MHz` (`12_000 ps`) | `333.333 MHz` (`3_000 ps`) | `200 MHz` |
| `800` | `24` (1200 MHz) | `100.000 MHz` (`10_000 ps`) | `400.000 MHz` (`2_500 ps`) | `200 MHz` |
| `1066` | `32` (1600 MHz) | `133.333 MHz` (`7_500 ps`) | `533.333 MHz` (`1_875 ps`) | `200 MHz` |

## LED indicators

- `led[0]` (`P30`): high when calibration and BIST complete (`debug1[4:0] == 5'd23`)
- `led[1]` (`M30`): inverted `bist_done`
- `led[2]` (`N30`): `PLLE2_ADV` `locked`

## Hardware & toolchain notes

- **Board reset pin (`AC24`)**: `board_rst_n` is driven high (`1'b1`) so the card's board reset input stays deasserted after configuration.
- **HR-bank `OSERDESE2` phase centering**: `clk_wiz.v` sets `CLKOUT0_PHASE = 33.750` (9 VCO taps = `+135°` of `ddr3_clk` across all three VCO settings), centering `controller_clk` between the CMD (`0..45°`) and DQ (`22.5..67.5°`) `OSERDESE2` output windows without `ODELAYE2`.
- **Higher speeds & dual-channel builds**: Default `DDR3_SPEED=667` targets stock `main` safely. For `DDR3-800` / `DDR3-1066` timing closure (`100–133.333 MHz` `controller_clk`), negated-edge IOI control launching, and dual-channel `IODELAY_GRP` replication (`DDR3-CH0` / `DDR3-CH1`), see PR [#47](https://github.com/AngeloJacobo/UberDDR3/pull/47) and PR [#48](https://github.com/AngeloJacobo/UberDDR3/pull/48).
- **Internal `VREF` for `SSTL15`**: Under `openXC7`, `nextpnr-xilinx` emits `VREF.V_675_MV` (the `SSTL135` level) for `SSTL15` banks; patching those banks to `VREF.V_750_MV` centers the read eye at `DDR3-800` / `DDR3-1066` (see `openXC7/nextpnr#20`).
- **Channel 0 note**: All 64 DQ and 8 DQS pins already constrained in `ypcb_00338_1p1_ddr3.xdc` belong to Channel 0 (the 9th ECC byte lane is not enabled in this demo).
