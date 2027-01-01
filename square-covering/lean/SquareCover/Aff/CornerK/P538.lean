import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1433 : run (boxS T true true) 60 8110080 4276224 147456 147456 4096 8192 0x21070e0c39084c830e70c3830e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1434 : run (boxS T true true) 60 8110080 4571136 147456 147456 0 8192 0x2108720107041e4041c1079c01c0790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1435 : run (boxS T true true) 60 8404992 2506752 147456 147456 0 8192 0x107041e0107041e4041c1079c20090272402409c9c90802409c900902727279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
