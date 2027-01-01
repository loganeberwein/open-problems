import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2176 : run (boxR T) 60 1310720 1835008 262144 262144 81920 90112 0x41e10708090272402409c9e041c02409c900902727b0421c209027820900782703240021e1e041c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2177 : run (boxR T) 60 1703936 1310720 131072 262144 81920 90112 0x21080c393030e4e70030e7842030e4c0c3939e0430e09c10c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2178 : run (boxR T) 60 1966080 1310720 131072 262144 81920 90112 0x21080c393030e4e70842030e4c0c3939e0430e0c9c10c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
