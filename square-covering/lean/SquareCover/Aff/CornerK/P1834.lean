import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4848 : run (boxR T) 60 1245184 1376256 65536 65536 368640 376832 0x30e0c390c8130e7038304e40e0c39e041c1078070409e410270e0824209c09079c30e041c1390c3810701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4849 : run (boxR T) 60 1245184 1507328 65536 65536 368640 376832 0xe0390c804e7040c9c10781087080e4209e4304e04c1079e0c1078107041e43041e0c39c210870421e0c39041c38070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
