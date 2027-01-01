import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4510 : run (boxR T) 60 393216 393216 131072 131072 344064 352256 0x209083270241e0824320c9c20907908241c20908278209070824209e7041c3810704e4070e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4511 : run (boxR T) 60 131072 786432 131072 262144 344064 352256 0x320c907041e041c139041c381070e70c3830e430e0c39e041c381070e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
