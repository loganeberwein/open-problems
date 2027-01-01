import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1024 : run (boxS T true false) 60 9289728 4063232 147456 131072 4096 8192 0x701e00c39c030e790c3830e701c078030e700c39e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1025 : run (boxS T true false) 60 4866048 3407872 147456 262144 8192 16384 0x20c390c830e70c830e430e0c39e0c3830e430e0c39c30e0c1390c3830e7903830e4320c9c3213830e0c390704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
