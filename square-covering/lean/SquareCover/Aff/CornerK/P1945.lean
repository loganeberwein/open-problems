import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5139 : run (boxR T) 60 589824 655360 65536 131072 401408 409600 0x30409e02420c39c10827902420c39c20c390383041e78301e024c390870c3832421321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5140 : run (boxR T) 60 720896 655360 65536 131072 401408 409600 0x30e009c100e79041c027820390870830e421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5141 : run (boxR T) 60 655360 917504 131072 131072 401408 409600 0xe0c09390c3830e7024c09082782090270824209e43041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
