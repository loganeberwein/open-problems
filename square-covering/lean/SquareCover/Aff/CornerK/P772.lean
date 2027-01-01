import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2061 : run (boxR T) 60 1835008 1310720 262144 262144 73728 81920 0x10870421e0c381304e430e0c39c30e04c1390c3830e7b0421c1087830e04c1390c3830e70c38213084e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2062 : run (boxR T) 60 1835008 1835008 262144 262144 73728 81920 0x3b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
