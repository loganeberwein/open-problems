import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2713 : run (boxR T) 60 655360 1179648 131072 131072 147456 155648 0x30e0904320c9c0780701e70c07801e407041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2714 : run (boxR T) 60 655360 1441792 131072 131072 147456 155648 0x30e700c39e0830e41c0c390790841c107830e700c39c02780c3907030e4e41304e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
