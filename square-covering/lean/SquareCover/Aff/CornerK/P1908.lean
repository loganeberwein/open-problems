import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5044 : run (boxR T) 60 1703936 1179648 131072 131072 385024 393216 0x301e0c39084209c209080e781087038420c39e70409c09027808270824209e4209027041e0c8324320c39c0908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5045 : run (boxR T) 60 1703936 1441792 131072 131072 385024 393216 0x908270824301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5046 : run (boxR T) 60 1966080 1310720 131072 262144 385024 393216 0x108270409e0c3830e40701e04209c108279c320c3901c07810270409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
