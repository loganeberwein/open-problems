import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2057 : run (boxR T) 60 1179648 1179648 131072 131072 73728 81920 0x30e0241c3841321c21390c383210c870e7041c3821070241e4130e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2058 : run (boxR T) 60 1179648 1441792 131072 131072 73728 81920 0x20c84321c39020c39c030e7832101c870e7041c83041e410830e700c39e041c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
