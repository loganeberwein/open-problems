import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2343 : run (boxR T) 60 917504 1966080 131072 131072 114688 122880 0x30e0c39070c3830e41e0c384039c30e1030e79081304e70c3830e41c30e0c393830e1030e70c3840c39e4021e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2344 : run (boxR T) 60 1310720 1310720 262144 262144 114688 122880 0x107038240e09e040c8701e01c39c2090c3830e7b081324209c107810c870ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
