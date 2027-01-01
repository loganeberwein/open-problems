import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1413 : run (boxS T true true) 60 8404992 1327104 147456 147456 0 8192 0x107041e0107041e4041c1079c20090272402409c9c90802409c900902727279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1414 : run (boxS T true true) 60 8404992 1622016 147456 147456 0 8192 0x107041e0107041e4041c1079c20090272402409c9c90802409c900902727279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
