import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2615 : run (boxR T) 60 262144 262144 262144 262144 139264 147456 0x30e0c39070c3830e4209e0421c2090827b0c38324209c209082781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2616 : run (boxR T) 60 262144 786432 262144 262144 139264 147456 0x70e0c3930c3830e4039e041c107b0c832430e0c39c2090c3830e78209082708241ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2617 : run (boxR T) 60 786432 262144 262144 262144 139264 147456 0x30e0c2090827b03830e4209c30e0c393820907041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
