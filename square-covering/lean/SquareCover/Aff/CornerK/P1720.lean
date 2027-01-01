import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4549 : run (boxR T) 60 393216 1179648 131072 131072 344064 352256 0x30e0c3901c07807041e70c078301e410704209e0409c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4550 : run (boxR T) 60 393216 1441792 131072 131072 344064 352256 0x209070841e041c107904c13830e70841c107810704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4551 : run (boxR T) 60 131072 1703936 131072 131072 344064 352256 0x1027041e08243209c0908279082421c209087821070841e7041c107810827041e40907041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
