import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5067 : run (boxR T) 60 720896 917504 65536 131072 393216 401408 0x10708241e03830e421c30e0c3903830e790409c108327820901c3810701e704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5068 : run (boxR T) 60 917504 655360 131072 131072 393216 401408 0x30e04c1390c3830e704c0908278107038304e4209e4304e01c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5069 : run (boxR T) 60 917504 917504 131072 131072 393216 401408 0x30e01c390c38304e70380270409e43009e02409c20c0790383041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
