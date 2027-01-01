import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3775 : run (boxR T) 60 327680 1179648 65536 131072 286720 294912 0x3041e01c10790c1381072704c81324209e041c09027810270824e413204c39c320c90827908241c107820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3776 : run (boxR T) 60 458752 1179648 65536 131072 286720 294912 0x90708240e039e0824209c2039010783041e79040e0c39c30e0c390c8327820390c383041e70c13810704e41320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
