import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2044 : run (boxR T) 60 917504 786432 131072 262144 73728 81920 0x10872041c2090279082409c81082702409e7041e0241c80e090801e704e40e0804e4209c39c0904c13830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2045 : run (boxR T) 60 1179648 131072 131072 131072 73728 81920 0x2041c90324c1381070e0c0279070324e708130e41070209e041c083279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2046 : run (boxR T) 60 1179648 393216 131072 131072 73728 81920 0x2041c3901c3810c80e701e70c38304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
