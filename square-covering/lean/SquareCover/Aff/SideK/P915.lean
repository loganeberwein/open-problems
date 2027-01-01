import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2650 : run (boxR T) 60 262144 786432 262144 262144 368640 376832 0x3030e0c39e0380e40704e0c39c30e0c90c8327b0c3830e4320c9c3213830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2651 : run (boxR T) 60 786432 524288 262144 524288 368640 376832 0x30e0c3b0c813040e039ee038301ec2090827080e4321e04c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
