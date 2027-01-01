import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3871 : run (boxR T) 60 1376256 917504 65536 131072 294912 303104 0x9070e0c830e420c39c09079041c3820c908327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3872 : run (boxR T) 60 1507328 917504 65536 131072 294912 303104 0x70e0c390c3830e70c830e420c9e03840e1c30e0390c380e790c3830e430e0c39c20c90832780e103870c380e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
