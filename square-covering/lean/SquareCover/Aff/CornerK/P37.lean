import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p106 : run (boxS T true false) 60 3244032 262144 294912 262144 8192 16384 0x30e0c3904c1381304e70c3830e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p107 : run (boxS T true false) 60 3244032 786432 294912 262144 8192 16384 0x9082702409e0209c2090832790824209c2093820c90830e70824e7041c1382090827024e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p108 : run (boxS T true false) 60 3686400 262144 147456 262144 8192 16384 0x320c390c3830e70830e4321e0c3830e430e0c39c30e0c393904c8324c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
