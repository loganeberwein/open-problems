import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2642 : run (boxR T) 60 262144 262144 262144 262144 360448 368640 0x209070c382430e0c39e0c2107b030e0c39c0c8780e0c390380e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2643 : run (boxR T) 60 262144 786432 262144 262144 360448 368640 0x270380e430e0c39e0380e4320c9c320c93b0c3830e4321c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2644 : run (boxR T) 60 786432 524288 262144 524288 360448 368640 0x30e03b0c81070430e0c39ee038301ec2090827038324e04c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
