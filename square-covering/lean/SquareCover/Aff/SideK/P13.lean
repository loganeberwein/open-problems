import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p45 : run (boxS T true false) 60 4055040 393216 73728 131072 20480 24576 0x70009e008279e00087879030e0c3930c0c93830c8324e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p46 : run (boxS T true false) 60 3686400 786432 147456 262144 16384 24576 0xe039e0082790380e420908270e08241c39c320c9380e03908241c38070e70c83240c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p47 : run (boxS T true false) 60 3981312 786432 147456 262144 16384 24576 0x10c00c382780209e780021e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p48 : run (boxS T true false) 60 4276224 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
