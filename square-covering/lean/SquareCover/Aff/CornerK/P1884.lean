import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4978 : run (boxR T) 60 917504 393216 131072 131072 385024 393216 0x3041e04c09082790c38302409e704209c1078108701e42090270c824209e0841c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4979 : run (boxR T) 60 655360 655360 131072 131072 385024 393216 0x2130e0c90c383270c38304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4980 : run (boxR T) 60 589824 917504 65536 131072 385024 393216 0x90c3832704209e082430e0c39c2090c830e790c380701e41c30e01c3904c3830e78130e0c390870c8421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
