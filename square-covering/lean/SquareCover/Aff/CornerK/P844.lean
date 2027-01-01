import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2252 : run (boxR T) 60 1769472 851968 65536 65536 98304 106496 0x21087041e04c32010790c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2253 : run (boxR T) 60 1769472 983040 65536 65536 98304 102400 0xc387021e01c390c383024e7041c383041e410704e03824c32039079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2254 : run (boxR T) 60 1769472 983040 65536 65536 102400 106496 0xe0c39070c84e084c0900e790c8024e704c3802701e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2255 : run (boxR T) 60 1900544 655360 65536 131072 98304 106496 0x301e03901304e024c2139c1024c213830e780c380701e70301e01c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
