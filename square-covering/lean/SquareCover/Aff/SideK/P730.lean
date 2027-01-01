import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2111 : run (boxR T) 60 1179648 1441792 131072 131072 73728 81920 0x2041c90030e780721041c8727041c8041e41030e700c39e041c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2112 : run (boxR T) 60 1441792 1310720 131072 262144 73728 81920 0x870402420c013279e1e0c381304e420c39c302409e04c1390c09027830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2113 : run (boxR T) 60 1310720 1835008 262144 262144 73728 81920 0x3041e0107b08107242041c9c209082782041c90810727007824304e0079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
