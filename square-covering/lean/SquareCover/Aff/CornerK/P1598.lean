import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4240 : run (boxR T) 60 720896 589824 65536 65536 323584 327680 0x30e0c390c10783041e7041c2108278107024209e4108270824e0824209c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4241 : run (boxR T) 60 720896 720896 65536 65536 319488 327680 0x30e0c390c3830e70c38070e4107024209e04c20908279e0c3830e430e0c39c0701e01c07904c20908780708241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
