import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4759 : run (boxR T) 60 1114112 1376256 65536 65536 364544 368640 0x70e08241c1079041c107809070241e70c38070e4070e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4760 : run (boxR T) 60 1114112 1507328 65536 65536 360448 364544 0x301e0c390209c090827810708420c39e7041c1078027041e410701e0824209c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4761 : run (boxR T) 60 1114112 1507328 65536 65536 364544 368640 0x30824e0079041c381027041e70c381304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
