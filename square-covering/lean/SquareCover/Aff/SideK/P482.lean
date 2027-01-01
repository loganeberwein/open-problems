import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1392 : run (boxS T true true) 60 5013504 589824 294912 589824 32768 40960 0xc3830e7030e0c39e01304e40827020c39e030e0c39c0c3830e79c04c139020c39c03830e780c3830e7030e0c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1393 : run (boxS T true true) 60 5603328 589824 294912 589824 32768 40960 0xc3830e7030e0c39e0407009e020c39c0830e79c1009c02780c3830e7030e0c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1394 : run (boxS T true true) 60 5308416 1769472 589824 589824 32768 40960 0x20b082e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
