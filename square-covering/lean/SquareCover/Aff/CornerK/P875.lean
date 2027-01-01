import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2338 : run (boxR T) 60 688128 2064384 32768 32768 110592 114688 0x1c80e4107201c39e00e103801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2339 : run (boxR T) 60 753664 2031616 32768 65536 110592 114688 0x1087 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2340 : run (boxR T) 60 917504 1703936 131072 131072 106496 114688 0x204c13907081304e401e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2341 : run (boxR T) 60 917504 1966080 131072 131072 106496 114688 0x7021e0c9081304e41c204c13907810830e70420c39e70421c10878301e4204c13907081304e41e0420c39c10830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
