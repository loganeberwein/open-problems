import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2082 : run (boxR T) 60 458752 1376256 65536 65536 73728 77824 0x7209041c827203840e1c20908279041c8107241072041c9c80e0107901c38041e7082409e70e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2083 : run (boxR T) 60 458752 1376256 65536 65536 77824 81920 0x9320832420c9c9020c9013270e72 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2084 : run (boxR T) 60 458752 1507328 65536 65536 73728 81920 0x209082720824209c1390824209c8209083272720421c0902780824209e420908270241e01c20908279c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
