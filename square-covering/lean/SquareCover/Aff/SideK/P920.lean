import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2661 : run (boxR T) 60 1572864 1572864 524288 524288 376832 385024 0x203b0830ee0802701ec0e01c107bb032c3024039e0c039080e7b80270409e009c3b01c2039080e783080e42039eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2662 : run (boxR T) 60 262144 262144 262144 262144 385024 393216 0x30e0c930e0241c0e10c38070e7b0c3830e421c0701e0c390138301e7830e0c390c83270c8324ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
