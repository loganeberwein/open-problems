import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5490 : run (boxR T) 60 1179648 1703936 131072 131072 434176 442368 0x209070c03907803930c3830e4039e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5491 : run (boxR T) 60 1179648 1966080 131072 131072 434176 442368 0x2102704209e0421c07900938093082409e70209c3830e420900e7082430e0c39e082430e09c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5492 : run (boxR T) 60 1441792 1835008 131072 262144 434176 442368 0xe039082704c1380930241e41e04c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5493 : run (boxR T) 60 1703936 1310720 131072 262144 434176 442368 0x210701e01c8241027041e03240e039c083279c101c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
