import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2618 : run (boxR T) 60 655360 786432 131072 262144 139264 147456 0x1304e084c139304c38301e4320c39e082430e0c079c320c90c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2619 : run (boxR T) 60 917504 786432 131072 262144 139264 147456 0x1070024e41e0420930824e0c3830e4c32139c1084c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2620 : run (boxR T) 60 1310720 262144 262144 262144 139264 147456 0x1070e0c904c383270c8243209e0c382430e0c39c2090c3830e7b0241c38108270209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
