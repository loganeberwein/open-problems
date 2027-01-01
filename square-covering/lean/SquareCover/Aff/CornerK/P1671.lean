import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4423 : run (boxR T) 60 393216 393216 131072 131072 335872 344064 0x20c90c83270824209e0c3830e43209c209082790841c20907810708241e7041c1381027041e410701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4424 : run (boxR T) 60 131072 786432 131072 262144 335872 344064 0x1070e041c39041c381070e70c3830e430e0c39e041c381070e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
