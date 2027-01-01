import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2005 : run (boxR T) 60 1900544 393216 65536 131072 73728 81920 0xc3830e7030e1e01c3903830e4c30e0c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2006 : run (boxR T) 60 2031616 393216 65536 131072 73728 81920 0xc3830e7030e0c39e030e0c9c0c3879020c39303830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2007 : run (boxR T) 60 1638400 655360 65536 131072 73728 81920 0x204c21390700393821304e41e0c380701e41c07009e01c0790790c138304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
