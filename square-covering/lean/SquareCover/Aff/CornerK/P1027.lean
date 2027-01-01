import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2747 : run (boxR T) 60 1703936 1703936 131072 131072 147456 155648 0x30e01c107901c07810270409e70c107809070830e420c39e407041e02409c20c390830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2748 : run (boxR T) 60 1703936 1966080 131072 131072 147456 155648 0x30e0c10790c383041e7041c1078090270824209e4107041e02409c2039080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
