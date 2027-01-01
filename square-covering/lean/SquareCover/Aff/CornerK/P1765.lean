import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4672 : run (boxR T) 60 1507328 1114112 65536 65536 352256 360448 0xe0c10790383041e7041c107830e4107041e041c39e041c3830e41070e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4673 : run (boxR T) 60 1507328 1245184 65536 65536 352256 360448 0xe0c390383041e70c3830e43041e0c39e0c3830e430e0c39c30e0c90c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
