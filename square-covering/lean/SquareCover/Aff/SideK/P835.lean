import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2412 : run (boxR T) 60 1441792 1310720 131072 262144 131072 139264 0x10708241e0c107904c38304e704c8130e4209e04130e0c39c0c8780c8701e4204c0e0c939c070e0c9024c2138130e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2413 : run (boxR T) 60 1179648 1835008 131072 262144 131072 139264 0x90810830e700c9e704009c079e024321c1382090704e4320c9c30e090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
