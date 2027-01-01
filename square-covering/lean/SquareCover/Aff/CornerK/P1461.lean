import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3893 : run (boxR T) 60 65536 1441792 65536 131072 294912 303104 0x209304e04c390c3830e70c3830e4320c39e0c3830e430e0c9c30e090c380e7908241c20907820c90708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3894 : run (boxR T) 60 196608 1376256 65536 65536 294912 303104 0x107041e041c093904c8132708324209e0241c2093820908270e4320c9c320c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
