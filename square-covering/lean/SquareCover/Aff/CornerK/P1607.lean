import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4263 : run (boxR T) 60 2031616 327680 65536 65536 319488 323584 0x10c832701e01c07903830e41c30e0c39080e7830e0c39080e70c8430e0c39e70c3830e4103830e704321e0430e0c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4264 : run (boxR T) 60 1998848 327680 32768 65536 323584 327680 0x30e041c3908324209c2108278320c90c380e704320c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
