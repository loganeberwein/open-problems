import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2031 : run (boxR T) 60 393216 1966080 131072 131072 73728 81920 0x70c8132420c9e0203901c80e79010784041e00879c20c908327807041c8241072041c9e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2032 : run (boxR T) 60 589824 1114112 65536 65536 73728 81920 0xe1070c83241e041c0e0107900e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2033 : run (boxR T) 60 589824 1245184 65536 65536 73728 81920 0x9070841c1380804e409e43204c39e04c138240c39c1302102782420079e0030e79020907830421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
