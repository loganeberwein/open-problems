import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2947 : run (boxR T) 60 720896 589824 65536 65536 188416 196608 0x90c8270e0c38421c90132703830e4209e041c3830e4320c39c30e0c90c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2948 : run (boxR T) 60 720896 720896 65536 65536 188416 196608 0xe0390c38027009e70c38130e40e0c0279e0c107807041e40702421e0c1079c090270e0421c079024c1383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
