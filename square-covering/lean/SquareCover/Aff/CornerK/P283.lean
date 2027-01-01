import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p773 : run (boxS T true false) 60 5455872 2883584 147456 262144 8192 16384 0x2090830e70830e420c39e0380e430e0c39c30e0c390c3830e790830e420c39c0e0c93830e0c390c83270c8324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p774 : run (boxS T true false) 60 5750784 2883584 147456 262144 8192 16384 0x30209e041c10387908242039c20390830e7810c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
