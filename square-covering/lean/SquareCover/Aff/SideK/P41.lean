import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p128 : run (boxS T true false) 60 4644864 3604480 73728 65536 18432 20480 0x107041e041c1079041c1078107041e7041c10781070241e410704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p129 : run (boxS T true false) 60 4497408 3538944 73728 131072 20480 24576 0x107041e041c107904c38130e704c138130e41e041c1078107041e4130e04c9c130e04c39079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
