import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4013 : run (boxR T) 60 2064384 196608 32768 65536 307200 311296 0x30e0c390380e70c8430e0c39e0c3832430e0c39c10c3830e79041c10781070380e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4014 : run (boxR T) 60 1900544 393216 65536 131072 303104 311296 0x107041e041c1079084320c9c2108278108270421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4015 : run (boxR T) 60 2031616 393216 65536 131072 303104 311296 0x10827041e0421c10790c3830e40701e01c39c2090c3830e78320901c3830e7082430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
