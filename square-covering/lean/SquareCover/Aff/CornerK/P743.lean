import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1979 : run (boxR T) 60 1114112 393216 65536 131072 73728 81920 0x2090827080e409e041c2090827908430e0c39c090327810c3832708243209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1980 : run (boxR T) 60 1245184 393216 65536 131072 73728 81920 0x107041e0841c10790320c39c10827832101c3830409e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1981 : run (boxR T) 60 1376256 65536 65536 65536 73728 77824 0x30e0c3930c3830e4e0c3830e4c30e0c3939070c3830e4c301e0c393830e0c3930c3830e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
