import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1912 : run (boxR T) 60 131072 1179648 131072 131072 65536 73728 0x7041e01c1079041c107830e1070c3841e7041c10878107041e41087040e09e0c3841c30e1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1913 : run (boxR T) 60 131072 1441792 131072 131072 65536 73728 0x20241c900780e70c10783041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1914 : run (boxR T) 60 327680 1114112 65536 65536 65536 73728 0x20139080e7013241e0c21027840e009079c209070e0824209c908093279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
