import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5391 : run (boxR T) 60 65536 2031616 65536 65536 425984 434176 0xe0c3903830e70c107830e43041e0c39e0c3832430e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5392 : run (boxR T) 60 196608 1966080 65536 131072 425984 434176 0x1070824209e0824209c0e0c3903830e79041c209082780907080e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5393 : run (boxR T) 60 393216 1835008 131072 262144 425984 434176 0xe0c3903830e70c13813041e4301e0c1079e0c3830e430e0c39c3041e0c390c1078301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
