import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5339 : run (boxR T) 60 655360 393216 131072 131072 425984 434176 0x30e0c390c3830e70c3830e4301e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5340 : run (boxR T) 60 851968 131072 65536 131072 425984 434176 0x32090c380e704320c9e0c824209c10c380e790c830e40701e0c39c301e0c390c3830e7830e0908270c383240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
