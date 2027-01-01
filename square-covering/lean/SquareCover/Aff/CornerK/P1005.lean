import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2686 : run (boxR T) 60 262144 262144 262144 262144 147456 155648 0x30e0c39070c3830e4209e04209c2090827b0c3830e409c20c9082781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2687 : run (boxR T) 60 262144 786432 262144 262144 147456 155648 0x130e0c0790701c3830e41e043209c210827b0c3830e40e039c2090c3830e7820908270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2688 : run (boxR T) 60 786432 262144 262144 262144 147456 155648 0x130209e0c2090827b080e4209c0e0c390781070421ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
