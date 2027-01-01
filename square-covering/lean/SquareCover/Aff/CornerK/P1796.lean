import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4755 : run (boxR T) 60 1114112 1179648 65536 131072 360448 368640 0x1304e0c390c82704c3830e4209e0c382421c2090790c8243209c2108278210827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4756 : run (boxR T) 60 1245184 1114112 65536 65536 360448 368640 0x107041e0c39041c107830e70c3830e430e0c39e0c3830e430e0c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
