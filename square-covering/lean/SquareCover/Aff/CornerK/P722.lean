import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1928 : run (boxR T) 60 491520 1376256 32768 65536 69632 73728 0x41c80e41072039e0041e10107801e79001e1c107208421c39041c820908270e78010780409e4087041e0090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1929 : run (boxR T) 60 458752 1507328 65536 65536 65536 69632 0x107084209c10780824209e42090c82704e040e1c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
