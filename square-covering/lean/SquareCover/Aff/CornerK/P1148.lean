import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3071 : run (boxR T) 60 983040 196608 65536 65536 212992 221184 0x2100278302430e09e70c8070e413208324c39e0c384082421e01079c10830e7024e0824209c3209390824c82093279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3072 : run (boxR T) 60 917504 393216 131072 131072 212992 221184 0x2090c108278070240e00279e70421c209381070824e420932083240c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
