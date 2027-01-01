import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3150 : run (boxR T) 60 131072 393216 131072 131072 229376 237568 0x70409e0c390384301e09c2090827807041e701c3810701e41027041e08421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3151 : run (boxR T) 60 327680 131072 65536 131072 229376 237568 0x301e0903830e701c0780e430e0c39e0421c1038790241c2090878209070c380e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3152 : run (boxR T) 60 458752 131072 65536 131072 229376 237568 0x2102708420c39e01c07904c138090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
