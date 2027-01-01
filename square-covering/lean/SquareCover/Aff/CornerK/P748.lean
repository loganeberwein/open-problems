import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1995 : run (boxR T) 60 1376256 720896 65536 65536 73728 77824 0xc387021e01c0790c0393830e0c3930c3830e4e7021c007878240c393013830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1996 : run (boxR T) 60 1376256 720896 65536 65536 77824 81920 0x30e0930c82421e040e0c39c10c3830e79080e7040c39c0780c3830e7024201c9e4320c0c9079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1997 : run (boxR T) 60 1507328 589824 65536 65536 73728 81920 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
