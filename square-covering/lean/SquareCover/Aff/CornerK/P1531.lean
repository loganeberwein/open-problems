import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4068 : run (boxR T) 60 1441792 1179648 131072 131072 303104 311296 0x107041e024209c107902409c3820c90c830e702409e70c81070e4320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4069 : run (boxR T) 60 1441792 1441792 131072 131072 303104 311296 0x130e081304e409c20c39027901c380902701e70c38090704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
