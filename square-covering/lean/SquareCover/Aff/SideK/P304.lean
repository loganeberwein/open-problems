import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p872 : run (boxS T true true) 60 3981312 5603328 147456 294912 24576 32768 0x2090827208072432041c9c390824209c83204c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p873 : run (boxS T true true) 60 4276224 5013504 147456 294912 24576 32768 0x3080e42039e041c041e0107901078041e7901c0e0079038041e7810701078041e4041e01079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p874 : run (boxS T true true) 60 4571136 5013504 147456 294912 24576 32768 0x30e041c107901c078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
