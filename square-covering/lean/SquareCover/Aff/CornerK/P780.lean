import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2079 : run (boxR T) 60 1507328 196608 65536 65536 86016 90112 0x1030e0c39c0c3830e780c3830e7030e0c39e702408327204070e0c079c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2080 : run (boxR T) 60 1376256 393216 65536 131072 81920 90112 0xe02409c390830e4c0c393830e0c39004e70c3830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2081 : run (boxR T) 60 1507328 393216 65536 131072 81920 90112 0x10c1078700724041c9e0c0790c0907830e41c30e041c3901327830e0c3930c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
