import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2173 : run (boxR T) 60 1179648 1441792 131072 131072 81920 90112 0x30e7009e0c0790c80c393030e41e7009c0840e09e102093808421e7801e408241e030e4c0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2174 : run (boxR T) 60 1441792 1179648 131072 131072 81920 90112 0x90c1032780e701072420409c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2175 : run (boxR T) 60 1441792 1441792 131072 131072 81920 90112 0x30e7010724041c39e1010780c393030e4e7004c39c1030e7809027242030e41c0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
