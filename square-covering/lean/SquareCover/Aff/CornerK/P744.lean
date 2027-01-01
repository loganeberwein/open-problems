import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1982 : run (boxR T) 60 1376256 65536 65536 65536 77824 81920 0x30e0c3930c07830e4e0c3830e4c30e0c3939070c38070e4c0c938301e0c3930c38070e4e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1983 : run (boxR T) 60 1376256 196608 65536 65536 73728 81920 0x107024209e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1984 : run (boxR T) 60 1507328 65536 65536 65536 73728 77824 0x380e4e00e03939070c3830e4c30e0c393830e0c3930c3830e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
