import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p902 : run (boxS T true true) 60 4128768 6488064 589824 589824 32768 40960 0x107041e041c107b041c8102724107202409c9c10781072024209c90409c8209082727002409e40090279ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p903 : run (boxS T true true) 60 2949120 7667712 589824 589824 32768 40960 0xe041c107901078107041e70c841e01078107041e4107041e041c139c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
