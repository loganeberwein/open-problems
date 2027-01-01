import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2665 : run (boxR T) 60 1572864 524288 524288 524288 385024 393216 0x1087021e04c13b0c3810701ee0c1304e3b0c382c30e03b820908270209e02093b082090827030e0c39eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2666 : run (boxR T) 60 262144 1572864 262144 524288 385024 393216 0x20b02e0830ec20c0380e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2667 : run (boxR T) 60 786432 1310720 262144 262144 385024 393216 0x3900e70c3832430e0c9e00e4039c30e0c90c38327b08421c38210870ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
