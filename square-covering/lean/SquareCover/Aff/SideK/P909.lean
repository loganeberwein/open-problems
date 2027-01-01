import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2634 : run (boxR T) 60 1572864 1572864 524288 524288 344064 352256 0x2041c3b02409c1078090270c84321ee0c3830ec090270c84321e02409c321087bb0c3830ec30e0c3b830e0c3b0382ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2635 : run (boxR T) 60 262144 262144 262144 262144 352256 360448 0x2090382708420c9e0c0e0393b0321c3830e0c39080e70c3832430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2636 : run (boxR T) 60 262144 786432 262144 262144 352256 360448 0x827082430e039e0380e4321c3b0c8324c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
