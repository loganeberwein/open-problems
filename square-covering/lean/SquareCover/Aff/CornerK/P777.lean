import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2073 : run (boxR T) 60 917504 786432 131072 262144 81920 90112 0x30e04c390870c3830e40c39e084c1381030e70430e0c39e420c39c100e7040c39e043209c08790830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2074 : run (boxR T) 60 1179648 131072 131072 131072 81920 90112 0x1070409e041c1082790c3830e41c13830e0c390701c8301e4209e7009072410701e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
