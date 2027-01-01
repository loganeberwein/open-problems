import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4487 : run (boxR T) 60 983040 1966080 65536 131072 335872 344064 0x30e0409c027904201c079c1080701e7820c39082703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4488 : run (boxR T) 60 1179648 1310720 131072 262144 335872 344064 0x30e0c390c383270c3830e4301e09e0c3832430e0c39c304e0c10790c830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4489 : run (boxR T) 60 1441792 1310720 131072 262144 335872 344064 0x30e0c39041c3830e70c3832430e0c39e041c1078070e4107041e041c139c30e0c39041c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
