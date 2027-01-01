import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1423 : run (boxS T true true) 60 7372800 2949120 294912 589824 0 8192 0x30e041c10790c38107041e708107041e42041c1079e0c38107041e430e041c1079c2041c10790c8107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1424 : run (boxS T true true) 60 7962624 2654208 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
