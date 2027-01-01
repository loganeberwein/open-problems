import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2522 : run (boxR T) 60 917504 1310720 131072 262144 180224 188416 0xc3830e7030e01c9e00380e4e4c0e0c3930c3830404e04c39e41e0c3803930c84039e41c2100e703209e03209c3939087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2523 : run (boxR T) 60 786432 1835008 262144 262144 180224 188416 0x13038132421e0107b0c8241c107832e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
