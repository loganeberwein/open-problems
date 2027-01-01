import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1761 : run (boxS T true true) 60 9142272 5308416 294912 589824 8192 16384 0x41c10790304e70107041e4041c1079e030e40c39c0c139030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1762 : run (boxS T true true) 60 8552448 6488064 294912 589824 8192 16384 0x2041c10790107041e7041c8107241072041c39e0107041e4041c1079c1072041c39041c8107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
