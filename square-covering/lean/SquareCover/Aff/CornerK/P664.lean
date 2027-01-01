import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1770 : run (boxS T true true) 60 8110080 8994816 147456 147456 8192 16384 0x10701078107041e4041e041c10879e038041e4041e010279c090272102409c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1771 : run (boxS T true true) 60 8110080 9289728 147456 147456 8192 16384 0x107010783041e4041e041c1079e08041e4201079c1072102409c879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
