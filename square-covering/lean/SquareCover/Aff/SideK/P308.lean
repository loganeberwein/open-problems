import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p883 : run (boxS T true true) 60 3833856 7962624 294912 294912 24576 32768 0x9027041e0824209c213902409c090782090827270024209e4041e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p884 : run (boxS T true true) 60 4423680 7667712 294912 589824 24576 32768 0x107041e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p885 : run (boxS T true true) 60 3686400 8552448 147456 294912 24576 32768 0x2090827900824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p886 : run (boxS T true true) 60 3981312 8404992 147456 147456 24576 32768 0x304c81324209e0090780824209e404e0139c13204c90879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
