import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1969 : run (boxR T) 60 917504 262144 131072 262144 73728 81920 0x30e032409c139020c9c0780907270c81304e43209e04c1381304e40701e01c079c1304e04c13901c07807009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1970 : run (boxR T) 60 589824 655360 65536 131072 73728 81920 0x2090c82720804e42039c20c9027904c381070e4320c9c30e0c9381087041e0079041c13807041e7083240c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
