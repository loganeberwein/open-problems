import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5059 : run (boxR T) 60 720896 65536 65536 65536 393216 401408 0x2039080e70c3830e430e0c39e0c3832430e0c9c3210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5060 : run (boxR T) 60 720896 196608 65536 65536 393216 401408 0xe0390380e70c38070e43041e04c39e0c3830e430e0c9c30e090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5061 : run (boxR T) 60 655360 393216 131072 131072 393216 401408 0x7041e041c3904209c20903832782090c383270421e701c07830e41087041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
