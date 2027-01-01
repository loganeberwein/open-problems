import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3040 : run (boxR T) 60 1966080 262144 131072 262144 204800 212992 0x30e0c390c383270c380701e41304e09e0c38240e039c30e090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3041 : run (boxR T) 60 1835008 786432 262144 262144 204800 212992 0x30e0420c39c0327b0c07807041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3042 : run (boxR T) 60 131072 1179648 131072 131072 204800 212992 0x1070e0c39084c0c87808270e41c30e0c90380e7830e0c39308430e0c39e7040c383270209e03209c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3043 : run (boxR T) 60 131072 1441792 131072 131072 204800 212992 0x32090c3830e70c830e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
