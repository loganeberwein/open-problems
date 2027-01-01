import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2061 : run (boxR T) 60 1343488 753664 32768 32768 77824 81920 0x2409c900390270e7201c09027830e42130c80e409e0409c108279c041c90c832104c8041e70e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2062 : run (boxR T) 60 1409024 688128 32768 32768 77824 81920 0x3084e04c0939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2063 : run (boxR T) 60 1409024 753664 32768 32768 77824 79872 0x30e090c13830e70c07830e413084e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2064 : run (boxR T) 60 1409024 753664 32768 32768 79872 81920 0x1070409e01c07903830e70404e09c01c90107278070041e1e430324e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
