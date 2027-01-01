import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2973 : run (boxR T) 60 1179648 1310720 131072 262144 188416 196608 0x30e0c39004e70c383241300e4e00e4c30e0c3939e00e4301e01c079c0e0c3901c827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2974 : run (boxR T) 60 1441792 1310720 131072 262144 188416 196608 0x20c9303830e41e0c383240e0c39c10c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2975 : run (boxR T) 60 1310720 1835008 262144 262144 188416 196608 0x2108270824209e0824209c3b0c38301ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
