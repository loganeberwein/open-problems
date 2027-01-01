import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4238 : run (boxR T) 60 589824 720896 65536 65536 323584 327680 0x301e01c1079042039c2090827810380e7082420c9e704209c0938108270824e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4239 : run (boxR T) 60 720896 589824 65536 65536 319488 323584 0x301e0c07901c107807041e7041c209082781070824209e4209082704e082421c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
