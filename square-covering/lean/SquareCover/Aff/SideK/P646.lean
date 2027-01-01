import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1856 : run (boxS T true true) 60 9142272 5603328 294912 294912 40960 49152 0x107041e041c1079041c1078100e7040c39e7041c1078107041e4107041e0420c39c10830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1857 : run (boxS T true true) 60 8552448 6488064 294912 589824 40960 49152 0x7201c9041c810727041e041c81070e410870e041c1079c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1858 : run (boxS T true true) 60 9142272 6193152 294912 294912 40960 49152 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
