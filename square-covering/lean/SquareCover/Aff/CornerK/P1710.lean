import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4522 : run (boxR T) 60 589824 720896 65536 65536 344064 352256 0xe0390c3830e70c3830e430e0c079e0c3830e430e0c39c30e0c390c07807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4523 : run (boxR T) 60 720896 589824 65536 65536 344064 352256 0x30e0c390c38301e70c3830e4070e01c079e0c3830e4301e0c39c30e0c39041c082781070209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4524 : run (boxR T) 60 720896 720896 65536 65536 344064 352256 0x1082708240e039e0824209c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
