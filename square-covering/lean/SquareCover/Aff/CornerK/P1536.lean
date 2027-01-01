import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4079 : run (boxR T) 60 1966080 1441792 131072 131072 303104 311296 0x20c9304e0c80930e41c20c390790830e704c13820c90708241e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4080 : run (boxR T) 60 1638400 1638400 65536 65536 303104 311296 0x130e084c21027908304e70c380701e420c39e0c107824304e0c39c070e01c07900e41c0907810704209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4081 : run (boxR T) 60 1638400 1769472 65536 65536 303104 311296 0x20c901c078070e7082420c9e0840e1c20390c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
