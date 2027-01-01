import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1624 : run (boxS T true true) 60 6488064 3538944 589824 1179648 40960 49152 0x1030e70430e0c39e041c107b0430e0c39c10c3830e78107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1625 : run (boxS T true true) 60 7667712 589824 589824 589824 40960 49152 0x20c390270830e409e0824039c09030e7b0830e409c20c3900e78090830e702420c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1626 : run (boxS T true true) 60 7667712 1769472 589824 589824 40960 49152 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
