import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4742 : run (boxR T) 60 589824 1441792 65536 131072 360448 368640 0x90830e704209e0830e430e0c39c2090c3830e790c3830e430e09c0e0c390c3827830e090870c382421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4743 : run (boxR T) 60 720896 1441792 65536 131072 360448 368640 0x10827024209e0830e430e0c39c20c390c3830e790830e4070e04c9c30e0c390c38278070e04c90870c382421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
