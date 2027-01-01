import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4050 : run (boxR T) 60 294912 1900544 32768 65536 303104 307200 0x30e0c390327041e0c3830e4320c39c0c9079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4051 : run (boxR T) 60 360448 1900544 32768 65536 303104 307200 0x1070380e430e0c39e041c10380e790c380e430e0c39c320c390780e10c3830e70c3830e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4052 : run (boxR T) 60 294912 1900544 32768 65536 307200 311296 0x107041e0c83241c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
