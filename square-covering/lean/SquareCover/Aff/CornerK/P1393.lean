import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3726 : run (boxR T) 60 2031616 1179648 65536 131072 278528 286720 0x30e0c90c3830e70c382430e0c39e082430e09c21082790241c0907830e0c390830e70c3832420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3727 : run (boxR T) 60 1966080 1441792 131072 131072 278528 286720 0x7041e041c0790824209c2090c82781087041e7041c07830e421082704209e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
