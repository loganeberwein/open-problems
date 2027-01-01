import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4504 : run (boxR T) 60 2031616 1703936 65536 131072 335872 344064 0x30e090870c382421e0841c2090279041c13810270240c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4505 : run (boxR T) 60 1900544 1900544 65536 65536 335872 344064 0x90c380701e70383041e430e041c1079e0c10780930421e40e0c139c070e041c390841c1383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4506 : run (boxR T) 60 1900544 2031616 65536 65536 335872 344064 0x902703830e40e0c39e038070e430e0409c39c32090c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
