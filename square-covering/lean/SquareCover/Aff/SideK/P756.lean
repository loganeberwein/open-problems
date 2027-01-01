import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2185 : run (boxR T) 60 655360 786432 131072 262144 90112 98304 0x1082704e08421c209082790824209c82090827082409e7041e082409c3820390830e701e40241c9c301e01c07901387b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2186 : run (boxR T) 60 917504 786432 131072 262144 90112 98304 0x107040421e1e03830e41c3082409e0c0790c138041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2187 : run (boxR T) 60 1179648 262144 131072 262144 90112 98304 0x30e103830e70430e0c39e0430e0c39c101c0780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
