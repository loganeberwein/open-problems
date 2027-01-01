import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2239 : run (boxR T) 60 1769472 65536 65536 65536 98304 106496 0x2107041e041c3210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2240 : run (boxR T) 60 1736704 196608 32768 65536 98304 102400 0x7200790c38301e41c320c393830e0c39301c38301e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2241 : run (boxR T) 60 1802240 196608 32768 65536 98304 102400 0xc3832720320c9c90c3830e4c30e0c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2242 : run (boxR T) 60 1769472 196608 65536 65536 102400 106496 0xc38070e72030e0c39c0790380e4c20c9380e03930c3830e4e704130e0830e4c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
