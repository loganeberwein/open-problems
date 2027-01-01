import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2647 : run (boxR T) 60 1310720 1572864 262144 524288 360448 368640 0x70840e09e041c0e09038327b01c3810870ee02409c0e0c9038327809070383240e09ec210870e08421c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2648 : run (boxR T) 60 1835008 1572864 262144 524288 360448 368640 0x20c3b0832e01c107832c10701e03bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2649 : run (boxR T) 60 262144 262144 262144 262144 368640 376832 0x3930c3830e4039e04c0907b0c3832430e0c39c0c3832780c3830e70c3830e4320c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
