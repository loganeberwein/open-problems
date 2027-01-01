import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3411 : run (boxR T) 60 720896 1376256 65536 65536 253952 262144 0x21070c8080e41e42039e03830e41c1308241e04c210790879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3412 : run (boxR T) 60 720896 1507328 65536 65536 253952 258048 0x30e0c904c21078301e7084108270421e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3413 : run (boxR T) 60 688128 1507328 32768 65536 258048 262144 0x1072010790c830e40c39c20c908327832090380e70824130e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3414 : run (boxR T) 60 753664 1507328 32768 65536 258048 262144 0x38270301e09e021c079024c304e0c3938213082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
