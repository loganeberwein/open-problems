import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1393 : run (boxS T true true) 60 7815168 294912 147456 294912 0 8192 0x107041e041c1079040c39c1030e7810c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1394 : run (boxS T true true) 60 8110080 294912 147456 294912 0 8192 0x107041e041c1079040c39c1030e7810c38070e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1395 : run (boxS T true true) 60 7962624 884736 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
