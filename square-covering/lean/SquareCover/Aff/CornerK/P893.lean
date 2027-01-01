import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2389 : run (boxR T) 60 1998848 720896 32768 65536 114688 118784 0x2409c9030e04c139c0c3830e78090c3830e7030e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2390 : run (boxR T) 60 2064384 720896 32768 65536 114688 118784 0x303240c9e039009c02780870e4304e0c39c087021e0c90c3810704e780c1381304e7013041e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
