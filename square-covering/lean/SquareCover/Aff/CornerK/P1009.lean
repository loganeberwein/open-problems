import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2699 : run (boxR T) 60 1376256 720896 65536 65536 151552 155648 0x107024e0830e4c30e0c39390c8270830e4c20c393830e0c3930c3830e41e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2700 : run (boxR T) 60 1507328 589824 65536 65536 147456 155648 0x1070801e42039e03832420c9c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2701 : run (boxR T) 60 1507328 720896 65536 65536 147456 155648 0x902708300e41e42039e0380c139304c3830e4e40e0c9c0e0c3930c3830e4e0c3830e4c30e0c390790879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
