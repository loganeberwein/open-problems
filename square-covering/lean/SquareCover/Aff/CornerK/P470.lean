import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1254 : run (boxS T true true) 60 4571136 7372800 147456 294912 0 8192 0x41c0390790107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1255 : run (boxS T true true) 60 4276224 7815168 147456 147456 0 8192 0x824209e0107041e4041c1079c041e041c2041c9081072790107810708107242041c9e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1256 : run (boxS T true true) 60 4276224 8110080 147456 147456 0 8192 0x824209e0107041e4041c1079c041e041c2041c9081072790107810708107242041c9e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
