import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4453 : run (boxR T) 60 1769472 131072 65536 131072 335872 344064 0x20c39070830e4209e0c3830e4039c320c90c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4454 : run (boxR T) 60 1703936 393216 131072 131072 335872 344064 0x2107041e041c10790430e0c9c107810701e7041c1078130e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
