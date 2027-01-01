import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2408 : run (boxR T) 60 688128 2064384 32768 32768 114688 118784 0x870420c9e020908279024c138087082409e70324e00878408243209e00879c32041c901c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2409 : run (boxR T) 60 753664 2031616 32768 65536 114688 118784 0x701e0900e1082781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2410 : run (boxR T) 60 720896 2031616 65536 65536 118784 122880 0x3080e407209e0c384c30e1080e79084c38024e702421c38130e080e409c09390270c384e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
