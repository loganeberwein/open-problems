import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4951 : run (boxR T) 60 1114112 1769472 65536 65536 376832 380928 0x3041e041c0902790c10781070824209e702409c2090827821087041e4090270824209e084209c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4952 : run (boxR T) 60 1114112 1769472 65536 65536 380928 385024 0xe0c390830e70c13810702409e430e041c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4953 : run (boxR T) 60 1245184 1703936 65536 131072 376832 385024 0x10702409e02409c0e0c3903830e790409c0902780902703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
