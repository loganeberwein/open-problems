import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2957 : run (boxR T) 60 1179648 786432 131072 262144 188416 196608 0xe04c1390830e704c1381304e420c39e01c3810704e430e09c30e04c390c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2958 : run (boxR T) 60 1441792 786432 131072 262144 188416 196608 0x90830e702420c079e0c381304e430e039c0701e0241c090790c13830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2959 : run (boxR T) 60 1835008 262144 262144 262144 188416 196608 0x210708241e08241c10827b08241c10780827040e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
