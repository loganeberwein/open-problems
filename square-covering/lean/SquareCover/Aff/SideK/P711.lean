import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2052 : run (boxR T) 60 1277952 688128 32768 32768 73728 77824 0x132041c841321c107900e70e0409c210c382780701e430e0c139c0903272001e1c0900727904c80e03930093241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2053 : run (boxR T) 60 1277952 753664 32768 32768 73728 77824 0x90c8041c870e720430e09c0901c801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2054 : run (boxR T) 60 1245184 720896 65536 65536 77824 81920 0x90327041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
