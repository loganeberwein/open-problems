import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2180 : run (boxR T) 60 1638400 851968 65536 65536 90112 98304 0x30e0c3908700c9304e409e03824c30e09381304039e409c30e09303240c9e040c39c1013830e7903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2181 : run (boxR T) 60 1638400 983040 65536 65536 90112 98304 0x2108420c39c0278087021e702430e01c39e0430e1c210c078279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
