import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4175 : run (boxR T) 60 327680 1900544 65536 65536 315392 319488 0x320c907041e0c3830e40c9c107904c138107041e7041c1078107041e4130e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4176 : run (boxR T) 60 294912 2031616 32768 65536 311296 315392 0xe0390c3830e70c3830e40c9e0430e039c30e0c390c830e790c83241c107830e0c390c8327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
