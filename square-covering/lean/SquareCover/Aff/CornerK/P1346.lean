import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3604 : run (boxR T) 60 983040 1638400 65536 65536 270336 274432 0x1308409e0c107903827082432039c02780870824209e4107024e0c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3605 : run (boxR T) 60 983040 1638400 65536 65536 274432 278528 0x209304e0824c20902790c804e70c8090270e40c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3606 : run (boxR T) 60 983040 1769472 65536 65536 270336 274432 0x107041e0c07901c1381304e70209c824320390702409e08421c21038279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
