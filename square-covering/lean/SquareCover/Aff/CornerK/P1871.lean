import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4940 : run (boxR T) 60 1114112 1376256 65536 65536 376832 385024 0x90c827080e409e03830e42039c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4941 : run (boxR T) 60 1114112 1507328 65536 65536 376832 385024 0x902703830e420c39e0c38130241e40e0c1079c107041e041c390c138130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4942 : run (boxR T) 60 1245184 1441792 65536 131072 376832 385024 0x20903270241e00e1c07803209e430e039c20c390830e790824209c10380e78090c3830e708243209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
