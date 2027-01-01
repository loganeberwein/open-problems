import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p890 : run (boxS T true true) 60 3981312 8994816 147456 147456 24576 32768 0x107024209c10782090827242090827041e0824209c9e041c209082720824209c90824209c82090827279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p891 : run (boxS T true true) 60 3981312 9289728 147456 147456 24576 32768 0x107010782090827041e4027041e0824209c1079e041c209082720824209c90824209c82090827279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
