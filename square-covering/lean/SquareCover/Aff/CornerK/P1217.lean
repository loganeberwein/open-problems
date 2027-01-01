import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3257 : run (boxR T) 60 917504 1310720 131072 262144 237568 245760 0x3041e0c390c3830e7084c2090780701e41308241e04c079e041c03907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3258 : run (boxR T) 60 786432 1835008 262144 262144 237568 245760 0x10708421e0840701e0c39c090c3827b0824209c0e0908278210c80e7082420c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3259 : run (boxR T) 60 1310720 1310720 262144 262144 237568 245760 0x1070241e041c107b0380e41c30e0c3900e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
