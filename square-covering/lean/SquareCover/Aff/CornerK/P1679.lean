import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4445 : run (boxR T) 60 720896 917504 65536 131072 335872 344064 0x301e0c079041c1082781027024209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4446 : run (boxR T) 60 917504 655360 131072 131072 335872 344064 0x13041e0c1390c107807041e70824209c10380e7820908270240e039e420908270c380e430e0c39e024209c20390c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4447 : run (boxR T) 60 917504 917504 131072 131072 335872 344064 0xe0390c078301e70c3830e4301e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
