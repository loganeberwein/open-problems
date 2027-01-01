import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2931 : run (boxR T) 60 786432 1835008 262144 262144 180224 188416 0xe0c1079038304e7041c10781070e43041e041c39e0830e4209c041e041c903810727b0c8243209c0907832090c827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2932 : run (boxR T) 60 1179648 1310720 131072 262144 180224 188416 0x30e0c3904c0393803930c3830e4e7082430e0c3930c824039e0c824039c2090c3830e79e0c3830e407209c320390827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
