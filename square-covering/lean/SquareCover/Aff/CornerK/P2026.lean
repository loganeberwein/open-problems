import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5348 : run (boxR T) 60 1114112 393216 65536 131072 425984 434176 0x3210c3830e70321e04320c9c07903830e41c30e0c390827830e0c390270c8324209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5349 : run (boxR T) 60 1245184 393216 65536 131072 425984 434176 0xe0c3908270c38130e40e0c39e0c1381304e42039c320c90c3830e79041c10781082700e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
