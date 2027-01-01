import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3777 : run (boxR T) 60 327680 1376256 65536 65536 286720 290816 0x30e0c390c082783024209e70209c2090827808270824209e420908270e0824209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3778 : run (boxR T) 60 327680 1376256 65536 65536 290816 294912 0xe0c39038301e70c209082780270824209e41070824e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3779 : run (boxR T) 60 327680 1507328 65536 65536 286720 294912 0x30e0c390c3830e70c3830e430e0c39e0c38130e430e0c39c30e0c390c027830209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
