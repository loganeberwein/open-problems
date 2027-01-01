import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5376 : run (boxR T) 60 1769472 917504 65536 131072 425984 434176 0xe0c39070c3830e40e0c39e0c3830e40e039c3210c38301e79041c209027809070380e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5377 : run (boxR T) 60 1966080 786432 131072 262144 425984 434176 0x30e0c3903830e70c10781070380e41e4304e0c1079e080e42039c30e0c3903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5378 : run (boxR T) 60 65536 1114112 65536 65536 425984 434176 0x30e0c390c380e70c21087830e430841e0c39e038240e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
