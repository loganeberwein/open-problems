import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1733 : run (boxS T true true) 60 8404992 7815168 147456 147456 0 8192 0x10702409e0107041e4041c1079c107202409c107904c809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1734 : run (boxS T true true) 60 8404992 8110080 147456 147456 0 8192 0x10702409e0107041e4041c1079c107202409c1079041c809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
