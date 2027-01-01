import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4528 : run (boxR T) 60 1179648 262144 131072 262144 344064 352256 0x30e0c390c383270c8324209e0c824320c9c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4529 : run (boxR T) 60 1441792 131072 131072 131072 344064 352256 0x108270e0c390824c20907820908270841e70c3830e4027021e0209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4530 : run (boxR T) 60 1441792 393216 131072 131072 344064 352256 0x209087041e041c1079041c1078130e7041c138130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
