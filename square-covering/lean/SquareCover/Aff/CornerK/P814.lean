import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2173 : run (boxR T) 60 1769472 196608 65536 65536 94208 98304 0x10c3830e4c30e0c393830e0c3930c3830e4e70430e0c3930c3830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2174 : run (boxR T) 60 1638400 393216 65536 131072 90112 98304 0x30e0c90c3830e70c843204c39e030e0c39c210c107830e7908421c107807038421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
