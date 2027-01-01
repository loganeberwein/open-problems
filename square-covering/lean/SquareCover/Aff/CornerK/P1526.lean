import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4055 : run (boxR T) 60 294912 2031616 32768 65536 307200 311296 0x103870380e430e0c39e041c0e10c3830e790c3830e4320c39c320c90780e0390c3830e70c830e40c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4056 : run (boxR T) 60 360448 2031616 32768 65536 307200 311296 0x301e0c3901c10380e7807040e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
