import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1987 : run (boxR T) 60 491520 1114112 32768 65536 65536 69632 0x3084209c1078024209e4132041c0939e0084209e1020908278040e1e790421c204c9027830138080e409e41320139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1988 : run (boxR T) 60 458752 1114112 65536 65536 69632 73728 0x20902720138420139c2024c902790c8090704e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1989 : run (boxR T) 60 425984 1245184 32768 65536 65536 69632 0x20c9083272041c8241072041c9c9024c810720409c9041c8090272727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
