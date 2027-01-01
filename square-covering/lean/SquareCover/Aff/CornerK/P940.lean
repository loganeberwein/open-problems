import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2520 : run (boxR T) 60 1638400 1966080 65536 131072 122880 131072 0x10830e70420c39e0830e40701e09c20c3901c07827901c0781304e421c070e04c13908782107084e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2521 : run (boxR T) 60 1769472 1900544 65536 65536 122880 131072 0x10701e024c09390c382701c0781304e430e09e0c8241c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
