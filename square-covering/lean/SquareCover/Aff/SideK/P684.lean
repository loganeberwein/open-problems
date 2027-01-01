import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1972 : run (boxR T) 60 1376256 720896 65536 65536 69632 73728 0x701e0c3908409c0e090830e781038270430e09e701c07830e430e090c3830e70c38241304e0c39e0430e09c10c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1973 : run (boxR T) 60 1507328 589824 65536 65536 65536 73728 0x930830e4e0c381304e41c304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
