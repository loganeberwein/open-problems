import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4138 : run (boxR T) 60 1998848 196608 32768 65536 311296 315392 0x320c90c3830e70430e0c39e0430e0c39c10c83279041c0e0c39078039070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4139 : run (boxR T) 60 2064384 196608 32768 65536 311296 315392 0xe0c39070c3830e4039e0c3830e41c30e0c3903830e7904c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4140 : run (boxR T) 60 1998848 196608 32768 65536 315392 319488 0x30e0c39070c383242039e0c3830e40e0c39c210c3830e7904c10781070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
