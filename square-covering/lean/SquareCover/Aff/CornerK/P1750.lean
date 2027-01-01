import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4631 : run (boxR T) 60 1769472 393216 65536 131072 352256 360448 0x10c83270e041c13903830e41c30e0c90827830e0c3908270c842039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4632 : run (boxR T) 60 1966080 131072 131072 131072 352256 360448 0x30e0c390c3830e70c3813041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4633 : run (boxR T) 60 1900544 393216 65536 131072 352256 360448 0x30e0c3903830e701c8430e0c39e0c832430e0c39c10c38327904c093810703830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
