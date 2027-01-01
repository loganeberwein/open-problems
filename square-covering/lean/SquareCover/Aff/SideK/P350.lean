import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1009 : run (boxS T true true) 60 8478720 4497408 73728 73728 18432 20480 0x41c90c8107272082407201c9c1079041c8107241072041c9c0781072041c9041c810727041e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1010 : run (boxS T true true) 60 8478720 4644864 73728 73728 16384 20480 0x10720824209c90401c9c8209082701e7041e08421c1078107041e421087041e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
