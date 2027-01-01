import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5263 : run (boxR T) 60 196608 917504 65536 131072 417792 425984 0x2090827084209e082421c20908279040e0c9c2090827810827084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5264 : run (boxR T) 60 393216 655360 131072 131072 417792 425984 0x30e0c390c38301e70c1078107041e40704209e041c10380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5265 : run (boxR T) 60 393216 917504 131072 131072 417792 425984 0x304e0c0790c3830e704c1078308241e430841e041c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
