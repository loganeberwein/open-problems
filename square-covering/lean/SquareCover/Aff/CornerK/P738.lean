import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1967 : run (boxR T) 60 655360 131072 131072 131072 73728 81920 0xe09070c830e409e0824c30e090c380e7902430e039c1083278103827024320c39e70241c10878090327009e4041e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1968 : run (boxR T) 60 655360 393216 131072 131072 73728 81920 0x80e4209e04c108790421c20908278084209e7024c83204c390830e70e40824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
