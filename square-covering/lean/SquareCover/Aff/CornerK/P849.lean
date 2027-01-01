import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2267 : run (boxR T) 60 622592 1802240 32768 32768 98304 102400 0x41e00879021c10780824209e7083240c9e0021e1c1072041c9041c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2268 : run (boxR T) 60 589824 1769472 65536 65536 102400 106496 0x132082409c90272082413209c38087041e4093203824209c210279c90204c9072704e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
