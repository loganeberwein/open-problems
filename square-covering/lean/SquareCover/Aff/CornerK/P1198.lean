import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3207 : run (boxR T) 60 131072 655360 131072 131072 237568 245760 0x30e0c390c38070e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3208 : run (boxR T) 60 131072 917504 131072 131072 237568 245760 0x130824e0c830e409c20c90790c38130e7082409c0e090827820908270209e430e0c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3209 : run (boxR T) 60 393216 655360 131072 131072 237568 245760 0x301e0c3901c107830e701c3830e4108701e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
