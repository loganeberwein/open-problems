import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1766 : run (boxS T true true) 60 7815168 8552448 147456 294912 8192 16384 0x41c107904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1767 : run (boxS T true true) 60 8110080 8404992 147456 147456 8192 16384 0x1070c107810724209e010780702409e420139c210872104c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1768 : run (boxS T true true) 60 8110080 8699904 147456 147456 8192 16384 0x10701078107084e4041e041c9e0107802409e4041e0090279c10721041c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1769 : run (boxS T true true) 60 7815168 9142272 147456 294912 8192 16384 0x41c3901070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
