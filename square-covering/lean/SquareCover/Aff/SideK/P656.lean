import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1888 : run (boxS T true true) 60 9142272 5603328 294912 294912 49152 57344 0x107041e041c10790430e0c39c10c3830e7810870421e7041c1078107041e410c3830e70840701e0c39e0421c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1889 : run (boxS T true true) 60 8552448 6488064 294912 589824 49152 57344 0x72041c9041c810727041e041c8107241072041c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
