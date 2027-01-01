import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4245 : run (boxR T) 60 917504 655360 131072 131072 319488 327680 0x301e0c07901c107807041e7041c0e03908278107038240e039e420908270380e430e0c39e08242039c30e0c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4246 : run (boxR T) 60 917504 917504 131072 131072 319488 327680 0x30e0c390c1078304e70c3830e41082704209e0421c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4247 : run (boxR T) 60 1179648 262144 131072 262144 319488 327680 0x20390270c38301e40e0c39e0824320c9c0e0390380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
