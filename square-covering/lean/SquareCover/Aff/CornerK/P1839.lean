import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4862 : run (boxR T) 60 1114112 1638400 65536 65536 368640 376832 0x209082708421e041c10790824209c2108782108704e7041c38324130e0c9e0c3832430e0c0279c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4863 : run (boxR T) 60 1114112 1769472 65536 65536 368640 376832 0x9082708421e041c390824209c2108781070e7041c383241070e0c39e0c3832430e0c9c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
