import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2247 : run (boxR T) 60 1900544 196608 65536 65536 102400 106496 0xc3830e7030e0c39e030e039c0c3830e7907030e0c39c0c07830e780c3830e7030e0c39e421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2248 : run (boxR T) 60 2031616 131072 65536 131072 98304 106496 0x1304e04c13930824c2090380e78130840e09e41e04c138304e4c10704209e041c08790790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
