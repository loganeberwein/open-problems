import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3679 : run (boxR T) 60 196608 1638400 65536 65536 282624 286720 0x30e0c390c0827830209e70c2090827808270824209e420908270824e0824209c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3680 : run (boxR T) 60 196608 1769472 65536 65536 278528 286720 0x90704e08241c1390c38130e70c3830e430e0c0279e0824209c1382090827024e4130e04c39c30e0c390c08278304209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
