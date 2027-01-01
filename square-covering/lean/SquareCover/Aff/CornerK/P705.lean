import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1882 : run (boxR T) 60 1376256 65536 65536 65536 65536 69632 0xe0930c380e4e0824c20939070c3830e4c30e0c390780e0930c380e40e039e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1883 : run (boxR T) 60 1376256 65536 65536 65536 69632 73728 0x30e0c3930c3830e4e0c3830e4c30e0c3939070c3830e4c30e0c3907830e0c3930c3830e41e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1884 : run (boxR T) 60 1376256 196608 65536 65536 65536 73728 0x107030e41e0c3830e41c30e0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
