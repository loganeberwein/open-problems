import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4440 : run (boxR T) 60 589824 720896 65536 65536 335872 344064 0x30e0c390c38301e70c38301e407041e041c139e0c3830e4301e01c1079c301e01c1079041c13810827084e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4441 : run (boxR T) 60 720896 589824 65536 65536 335872 339968 0x301e0c1390c3830e7041c0827810704209e4107082409e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
