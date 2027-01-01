import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2984 : run (boxR T) 60 458752 851968 65536 65536 196608 204800 0x70209e00e0c9c390c0938013930c84e701c82404e1304e04c139e0c8241304e04c39c104c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2985 : run (boxR T) 60 458752 983040 65536 65536 196608 204800 0x30e0c390c3830e70c8243209e0c8243209c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
