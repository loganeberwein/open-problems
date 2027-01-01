import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2143 : run (boxR T) 60 1441792 1179648 131072 131072 81920 90112 0x3010724041c9e0c390c041c9010727830e708090270e40e02409c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2144 : run (boxR T) 60 1441792 1441792 131072 131072 81920 90112 0x1304e7010724041c139e090c041c901072780c393030e4e7004c139c10130e78090272430e030e409c0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2145 : run (boxR T) 60 1179648 1835008 131072 262144 81920 90112 0x2090827080e409e08243041e09c0c90008787810727b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
