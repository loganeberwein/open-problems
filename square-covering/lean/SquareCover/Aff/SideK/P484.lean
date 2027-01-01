import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1399 : run (boxS T true true) 60 6488064 3538944 589824 1179648 32768 40960 0xc39030e7030e40c39e04c13b030e40c39c0c390830e781304ee0c20bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1400 : run (boxS T true true) 60 7667712 589824 589824 589824 32768 40960 0x103830e70430e0c39e0c384304e04c139c104c1381304e7b0430e0c39c10c3830e78104c1381304e7041304e04c139ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1401 : run (boxS T true true) 60 7667712 1769472 589824 589824 32768 40960 0x20c3b032e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
