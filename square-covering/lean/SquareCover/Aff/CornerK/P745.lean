import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1985 : run (boxR T) 60 1507328 65536 65536 65536 77824 81920 0x4e0139070c3830e4c30e0c393830e0c3930c3830e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1986 : run (boxR T) 60 1507328 196608 65536 65536 73728 81920 0x1030e0c39c0c3830e7803827030e039e7040c832721e0408270209e021c08279c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1987 : run (boxR T) 60 1376256 393216 65536 131072 73728 81920 0x1302409e041c10790c38430e0c39c0904c3830241e780c3830e70301e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
