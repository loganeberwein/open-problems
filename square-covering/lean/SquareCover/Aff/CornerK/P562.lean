import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1504 : run (boxS T true true) 60 5308416 4128768 589824 589824 8192 16384 0x30e01c07901c078107041e70c3807240701e041c1079e041c107b0c3840701e041c1079c30e101c38107041e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1505 : run (boxS T true true) 60 6488064 2949120 589824 589824 8192 16384 0x107041e024209c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1506 : run (boxS T true true) 60 6193152 4128768 294912 589824 8192 16384 0x30e01c07901c078107041e70c380701e40701e041c1079e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
