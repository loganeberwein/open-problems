import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5379 : run (boxR T) 60 65536 1245184 65536 65536 425984 434176 0x30e0c390c3830e7041c210878130e410708421e0c39e0c38240e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5380 : run (boxR T) 60 196608 1179648 65536 131072 425984 434176 0x2108703824209e041c2090827908409c2090827810870824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5381 : run (boxR T) 60 65536 1376256 65536 65536 425984 434176 0x30e0c390c3830e7041c2108781070e410708421e041c39e0c382430e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
