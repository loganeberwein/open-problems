import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2913 : run (boxR T) 60 1179648 786432 131072 262144 180224 188416 0x1304e0409c102790409c102782090708241e704c07802700e0c9e402701e04c0939e04c13830e4209c30e0c39080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2914 : run (boxR T) 60 1441792 655360 131072 131072 180224 188416 0x3041e0c1390827084c138130e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
