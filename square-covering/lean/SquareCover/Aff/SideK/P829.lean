import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2394 : run (boxR T) 60 1900544 1245184 65536 65536 122880 126976 0xc870e0c90130e4c30e0c93830e130e7032130e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2395 : run (boxR T) 60 1900544 1245184 65536 65536 126976 131072 0x30039e009c0c07879027030e01c39c01c3878070e4030e4c30e0c939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2396 : run (boxR T) 60 2031616 1179648 65536 131072 122880 131072 0xe0c3930c3830e4e01c3830e4039c30e0c3900c39304c3830e4e790813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2397 : run (boxR T) 60 1966080 1441792 131072 131072 122880 131072 0x20c0e10879009c087830841e701e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
