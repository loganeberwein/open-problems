import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4113 : run (boxR T) 60 720896 589824 65536 65536 311296 315392 0x301e0c07901c1082780704209e704209c20938108270824e420930e084c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4114 : run (boxR T) 60 720896 589824 65536 65536 315392 319488 0x301e0c07901c102780704209e7041c209082781027082421e420930e0824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
