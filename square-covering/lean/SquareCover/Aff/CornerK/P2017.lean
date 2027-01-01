import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5326 : run (boxR T) 60 458752 131072 65536 131072 425984 434176 0x30e0c390c830e70c83241e0382430e0c39c30e0c390790430e09c2090c07827810708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5327 : run (boxR T) 60 327680 393216 65536 131072 425984 434176 0x1082708242039e04209c2090380e7908243209c20907820908270c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5328 : run (boxR T) 60 458752 393216 65536 131072 425984 434176 0x301e0c107904209c20908278108270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
