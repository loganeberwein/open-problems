import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4465 : run (boxR T) 60 393216 1179648 131072 131072 335872 344064 0x30e0c3901c1078070409e70c0780701e41082704209e04209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4466 : run (boxR T) 60 393216 1441792 131072 131072 335872 344064 0x107041e041c10790c381304e7041c1078107041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4467 : run (boxR T) 60 131072 1703936 131072 131072 335872 344064 0x2090827082421e08241c209079041c1078107041e708241c21078107041e410704e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
