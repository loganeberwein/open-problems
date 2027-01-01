import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5388 : run (boxR T) 60 65536 1769472 65536 65536 425984 434176 0x30e0390c3830e7041c107830e41070421e0c39e08240e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5389 : run (boxR T) 60 196608 1703936 65536 131072 425984 434176 0x1070824209e041c2090827908421c0e090382781070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5390 : run (boxR T) 60 65536 1900544 65536 65536 425984 434176 0xe0390c380e70c107830e43041e0c39e0c38243209c2090879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
