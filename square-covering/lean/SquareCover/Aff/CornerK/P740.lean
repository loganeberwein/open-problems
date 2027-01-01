import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1971 : run (boxR T) 60 720896 655360 65536 131072 73728 81920 0x70401e1e0c13903830e4c304e0c3903804e78320c9070c3841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1972 : run (boxR T) 60 655360 917504 131072 131072 73728 81920 0x1041c107810701e7024209c1027807024209e432090c830e70e0840e1c2090c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1973 : run (boxR T) 60 851968 655360 65536 131072 73728 81920 0x8701e01c07904c0c393830e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
