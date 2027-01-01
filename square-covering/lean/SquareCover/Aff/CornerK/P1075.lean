import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2881 : run (boxR T) 60 983040 1114112 65536 65536 172032 180224 0x10270840e1e084320c39c1030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2882 : run (boxR T) 60 983040 1245184 65536 65536 172032 176128 0xe0c3930c3830e4e04c3830e4c30e0c39390870c3830e4c32103830e7832103830e70430e0c9e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2883 : run (boxR T) 60 983040 1245184 65536 65536 176128 180224 0xe0c39390703830e4c30e0c393830e0c3930c3830e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
