import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1992 : run (boxR T) 60 1245184 720896 65536 65536 73728 81920 0x30e0c900e70840c39e02409c802409e4320c3902704e0c38241c2090130e79c10c3803270e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1993 : run (boxR T) 60 1179648 917504 131072 131072 73728 81920 0x301e0c841c390c10782101c8704e701c0780e410708421e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1994 : run (boxR T) 60 1376256 589824 65536 65536 73728 81920 0x107080e4209e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
