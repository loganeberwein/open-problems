import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2518 : run (boxR T) 60 2031616 1507328 65536 65536 122880 131072 0x107083041e420c1079e0383041e40e0c1079c107082409e08421c39041c090278210870e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2519 : run (boxR T) 60 1703936 1703936 131072 131072 122880 131072 0x30e10c8270841e01c3908421c1078130e704c13832430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
