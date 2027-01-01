import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2257 : run (boxR T) 60 589824 1703936 65536 131072 98304 106496 0x9072082420c9c900932704e0824209c107808702409e4320902720840e09c10879c908132082409c139083270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2258 : run (boxR T) 60 720896 1703936 65536 131072 98304 106496 0x1302039027800e1e404e0210279e01c07901c13201390327813021027840e01079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
