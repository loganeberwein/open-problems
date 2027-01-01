import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2263 : run (boxR T) 60 786432 1310720 262144 262144 98304 106496 0x1302409e04209c01e1013801e7b041c10780241e4204c139c04c938320904c8107270409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2264 : run (boxR T) 60 589824 1638400 65536 65536 98304 106496 0x2024c8130e009079032701324e4204c9c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2265 : run (boxR T) 60 557056 1769472 32768 65536 98304 102400 0x3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2266 : run (boxR T) 60 622592 1736704 32768 32768 98304 102400 0x2039027024e02090832790c810704e704e02090827840c80e409e021038279c1072041c9024c81087279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
