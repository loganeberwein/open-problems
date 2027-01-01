import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3507 : run (boxR T) 60 851968 1441792 65536 131072 262144 270336 0x304e03903827024c38203907024e420c9e03804e41c20930c3830e41e0824c0e0902790380e7908421c09027830841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3508 : run (boxR T) 60 983040 1441792 65536 131072 262144 270336 0x130841e0c1390c380e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3509 : run (boxR T) 60 655360 1703936 131072 131072 262144 270336 0x30e024209c390432041c39c108278209021c830e70409e701c1078301e41082704e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
