import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3268 : run (boxR T) 60 458752 458752 65536 65536 245760 253952 0x320841c10790c81070e708130e409e01c108780e4304e0c1079c070e0c390241c1381070409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3269 : run (boxR T) 60 131072 786432 131072 262144 245760 253952 0x130e0c09390c3830e7024c209382093082409e430e0c39e0c3830e40701e0c39c30e0c39041c10878301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
