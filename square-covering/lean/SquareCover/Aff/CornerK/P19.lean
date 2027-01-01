import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p52 : run (boxS T false false) 60 1835008 524288 262144 524288 16384 24576 0x1082704209e0409c1027808270209e4c10270409e0209c082793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p53 : run (boxS T false false) 60 1310720 524288 262144 524288 24576 32768 0x2090c3830e7082430e0c39e024c0938213084e4c093024e084c21393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p54 : run (boxS T false false) 60 1835008 524288 262144 524288 24576 32768 0x2090c3830e7082430e0c39e024c0938213084e4c093024e084c21393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
