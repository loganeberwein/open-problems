import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5382 : run (boxR T) 60 65536 1507328 65536 65536 425984 434176 0x30e0c390c3830e7041c2108781070e410708421e041c39e0382430e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5383 : run (boxR T) 60 196608 1441792 65536 131072 425984 434176 0x21087038240e09e041c2090827908421c0e090382781070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5384 : run (boxR T) 60 327680 1179648 65536 131072 425984 434176 0x107041e041c1079082430e0c39c108278209082704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
