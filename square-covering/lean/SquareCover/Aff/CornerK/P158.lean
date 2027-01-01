import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p422 : run (boxS T true false) 60 7815168 262144 147456 262144 16384 24576 0x1e03900e0930c3830e4e700e1c38070e40c39e08242130c3824e030e0c9c20939c070e0c390c3830e793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p423 : run (boxS T true false) 60 8110080 262144 147456 262144 16384 24576 0xe70824039e040e039c2103800e039e793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p424 : run (boxS T true false) 60 7962624 786432 294912 262144 16384 24576 0x30e041c390c381070e70c3830e40701e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p425 : run (boxS T true false) 60 8552448 262144 294912 262144 16384 24576 0x107041e041c10793041c0780c90327041e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
