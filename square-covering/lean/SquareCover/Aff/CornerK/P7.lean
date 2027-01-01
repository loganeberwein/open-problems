import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p16 : run (boxS T false false) 60 786432 524288 262144 524288 16384 24576 0x108270c380e430e039e0409c1027808270209e4c10270409e0209c082793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p17 : run (boxS T false false) 60 262144 524288 262144 524288 24576 32768 0x9027208421c902409c82108272720324c8209324cb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p18 : run (boxS T false false) 60 786432 524288 262144 524288 24576 32768 0x2090c07830e70c3830e40701e0c39e024c0938213084e4c093024e084c21393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
