import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4484 : run (boxR T) 60 851968 1703936 65536 131072 335872 344064 0x30e0c390c3832704c13824209e0c841c20908790840e1c30e0390c3830e7810704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4485 : run (boxR T) 60 983040 1703936 65536 131072 335872 344064 0x20908270380e430e039e082421c30e09082790841c20907810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4486 : run (boxR T) 60 851968 1966080 65536 131072 335872 344064 0x301e009c027904201c079c09080701e7830e0c390c3830e70c3830e43209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
