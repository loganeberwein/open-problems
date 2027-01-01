import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2735 : run (boxR T) 60 1376256 1703936 65536 131072 147456 155648 0x10c870e0c390c84321c3810701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2736 : run (boxR T) 60 1507328 1638400 65536 65536 147456 155648 0x2090827083041e420c1079e0381070e40e041c39c3210c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2737 : run (boxR T) 60 1507328 1769472 65536 65536 147456 155648 0x209080e703830e420c1079e0c1381070e430e041c39c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2738 : run (boxR T) 60 1376256 1966080 65536 131072 147456 155648 0x1070e0c9041c83270841e0421c39041c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
