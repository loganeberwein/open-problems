import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4018 : run (boxR T) 60 1769472 655360 65536 131072 303104 311296 0xe09038270c107830e43041e0c39e0824209c0e103827908421c304e0390c380e78107082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4019 : run (boxR T) 60 1638400 851968 65536 65536 303104 311296 0x130e0841c10790c38107041e70832420c9e0c380e430e039c1070e0c1079041c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
