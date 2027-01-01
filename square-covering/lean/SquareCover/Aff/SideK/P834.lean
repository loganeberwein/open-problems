import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2409 : run (boxR T) 60 262144 1572864 262144 524288 131072 139264 0xe70420c39e0c30e0907b0240c079c000e700c39e7830ee041c1380908272c30e010380e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2410 : run (boxR T) 60 786432 1572864 262144 524288 131072 139264 0x10830e70c810704e40c9e0c38241c30e107b009c07830e1070c384ee04209c38209082701ec3200827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2411 : run (boxR T) 60 1179648 1310720 131072 262144 131072 139264 0x209070421e030e0c39c2090c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
