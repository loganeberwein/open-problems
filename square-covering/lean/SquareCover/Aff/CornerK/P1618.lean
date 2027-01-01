import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4288 : run (boxR T) 60 294912 2031616 32768 65536 319488 323584 0xc907041e0c830e41c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4289 : run (boxR T) 60 360448 2031616 32768 65536 319488 323584 0x10c380e70c3830e4320c9e040e1c0e0390c3830e790c3830e40c9c107830e0c390c830e70c83241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
