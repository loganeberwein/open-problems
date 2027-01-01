import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2839 : run (boxR T) 60 1245184 1441792 65536 131072 163840 172032 0x130e041c10790c3832430e0c39c0c38301e7810c38070039e70402700e0c39e030e0c079c01c3830e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2840 : run (boxR T) 60 1441792 1179648 131072 131072 163840 172032 0x304e01c0790241c0907830e704c38107041e410704e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
