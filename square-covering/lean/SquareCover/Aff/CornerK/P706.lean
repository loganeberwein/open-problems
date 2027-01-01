import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1885 : run (boxR T) 60 1507328 65536 65536 65536 65536 73728 0x130c3824e024c20939070c3830e4c30e0c393820930c380e4e41e084c209381304e41c20930824e084c20939079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1886 : run (boxR T) 60 1507328 196608 65536 65536 65536 73728 0x1c80727041e00721c079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
