import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2022 : run (boxR T) 60 491520 1343488 32768 32768 73728 77824 0x20908270e08421c107908243209c82090827041e720209027808421e40702409e020908279c3204c903279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2023 : run (boxR T) 60 491520 1409024 32768 32768 73728 77824 0x870e01079084209c38041e72008784084209e1c32041c90c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2024 : run (boxR T) 60 458752 1376256 65536 65536 77824 81920 0xc932041c80902724107202409c9c90c813202409c9020907270e72 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
