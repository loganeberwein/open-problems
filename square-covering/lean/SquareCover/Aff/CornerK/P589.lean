import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1581 : run (boxS T true true) 60 6488064 3538944 589824 1179648 24576 32768 0x390c3830e702430e0c39e041c107b0430e0c39c10c3830e78107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1582 : run (boxS T true true) 60 7372800 294912 294912 294912 24576 32768 0x107041e041c107904c138107041e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
