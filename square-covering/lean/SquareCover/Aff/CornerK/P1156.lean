import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3091 : run (boxR T) 60 917504 1310720 131072 262144 212992 221184 0x209070382430e0c39e0c3830e430e0c39c320390c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3092 : run (boxR T) 60 786432 1835008 262144 262144 212992 221184 0x30e0c3b01c0900e7810270380e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3093 : run (boxR T) 60 1310720 1572864 262144 524288 212992 221184 0x30e04209c1027b0c3807021ee084209c1078304ec209082708241e0824c0e0c3900e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
