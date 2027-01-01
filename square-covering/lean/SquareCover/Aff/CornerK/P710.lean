import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1895 : run (boxR T) 60 1376256 589824 65536 65536 65536 73728 0x9070830e41e00e4c0c393830e130c384e41c0e0c3930c3830e4e084c21079079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1896 : run (boxR T) 60 1376256 720896 65536 65536 65536 73728 0x10841c1030e780c3827030e09e7041030e70430e0c39e030e09c0c38279e040701e0c9c101c07879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1897 : run (boxR T) 60 1507328 589824 65536 65536 65536 73728 0x107041e0093024e41c203824c30e139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
