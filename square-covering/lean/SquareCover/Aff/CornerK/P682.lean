import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1819 : run (boxS T true true) 60 9142272 5308416 294912 589824 40960 49152 0x30e09041c107830e70c3824107041e0c39e041c1078107041e4107041e041c1079c107041e041c1079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1820 : run (boxS T true true) 60 8847360 6488064 589824 589824 40960 49152 0x107041e041c107b024209c0782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1821 : run (boxS T true true) 60 7667712 7667712 589824 589824 40960 49152 0x3041e0c107b0241c20c90278107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
