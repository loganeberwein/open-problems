import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3255 : run (boxR T) 60 655360 1179648 131072 131072 237568 245760 0x13084e04c10790380e7038241c30e0c90380e782107040e039e4102703830e4304e0c39e00e09c30e0390c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3256 : run (boxR T) 60 655360 1441792 131072 131072 237568 245760 0x387030e09e01c0790209c2090382781070824e7041c07830e40e0930c380e40e0c39e08241c2090c38279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
