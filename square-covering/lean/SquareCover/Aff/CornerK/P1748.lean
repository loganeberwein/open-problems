import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4625 : run (boxR T) 60 1376256 851968 65536 65536 352256 360448 0x30e0c390c3830e70c3832430e0c9e0c3832430e0c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4626 : run (boxR T) 60 1376256 983040 65536 65536 352256 360448 0x30e0c390c3830e70c3832430e0c9e0c3832430e09c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4627 : run (boxR T) 60 1507328 851968 65536 65536 352256 360448 0xe0c10790383041e7041c107830e41304e0c39e041c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
