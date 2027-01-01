import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2369 : run (boxR T) 60 262144 786432 262144 262144 114688 122880 0x20901c078070e7030e0c39e04c01393b030e0c9c0e0390380e7830e0c390704c380701e420c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2370 : run (boxR T) 60 786432 262144 262144 262144 114688 122880 0x1304e0841c3930c3830e4e030e0c39c3b0c3832430e0c39c32090c3830e78209082704ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
