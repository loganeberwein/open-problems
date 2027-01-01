import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3935 : run (boxR T) 60 655360 1703936 131072 131072 294912 303104 0x30e0c390c1078301e7041c209082781070824209e41082703824009e039e041c209038279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3936 : run (boxR T) 60 655360 1966080 131072 131072 294912 303104 0x13041e04c390c3830e70c07830e4070421e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
