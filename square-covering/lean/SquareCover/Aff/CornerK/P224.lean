import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p601 : run (boxS T true false) 60 6488064 1572864 589824 524288 32768 40960 0x30e0c3903830e70c3830e430e0c39e0830e430209e0c39c30e0c3904c87b0c3830e430e0c39c30e0c3908278210704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p602 : run (boxS T true false) 60 7667712 1572864 589824 524288 32768 40960 0x20c908327041e0830e420c39c107b041c20390827809082708240c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
