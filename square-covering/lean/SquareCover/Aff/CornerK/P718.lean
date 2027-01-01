import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1918 : run (boxR T) 60 491520 1146880 32768 32768 65536 69632 0x70093842039c209027808241320c9e40932041c0c9079e0c084209e10c0e09080e780401e1e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1919 : run (boxR T) 60 458752 1114112 65536 65536 69632 73728 0x209072013842039c20241c902790c809070e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
