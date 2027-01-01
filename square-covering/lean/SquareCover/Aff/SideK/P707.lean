import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2038 : run (boxR T) 60 917504 131072 131072 131072 73728 81920 0x30e0c1390209c03830e7803830e7030e0c39e704c1381304e40c3830e7030e0c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2039 : run (boxR T) 60 917504 393216 131072 131072 73728 81920 0x4c90c3832704321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2040 : run (boxR T) 60 589824 589824 65536 65536 73728 81920 0x1072041c90c832704e0421c108278024209e41304e01c09079c030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
