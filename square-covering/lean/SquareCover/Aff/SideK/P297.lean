import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p854 : run (boxS T true true) 60 3981312 9289728 147456 147456 20480 24576 0xe09038279000790041e78038240e09e70824209c8210872420908272084c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p855 : run (boxS T true true) 60 4276224 8552448 147456 294912 16384 24576 0x107041e0107041e42041c1079c041c07908107041e7904c13830e04c139070c381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
