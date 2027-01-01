import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p399 : run (boxS T true false) 60 6045696 2359296 147456 262144 16384 24576 0x39027030e40c39e0c3830e430e0c39c30e04c10790c38304e79041c039027830e0c390c3830e70c3830e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p400 : run (boxS T true false) 60 6340608 2359296 147456 262144 16384 24576 0x107041e03830e420c39c30e0c390c3830e79041c10780c39030e703830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
