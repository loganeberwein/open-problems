import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p769 : run (boxS T true true) 60 2949120 3538944 589824 1179648 40960 49152 0x9027041e0824209c90824209c8209082727041e08241c38209070e4209c13b041c107813041ee041c8132c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p770 : run (boxS T true true) 60 4128768 3538944 589824 1179648 40960 49152 0x1070209082780824209e40824209e020908279e04c04e0209390827b041c1002409e781300241e4209ee01382c04e03bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p771 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 49152 57344 0xc3b0382e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
