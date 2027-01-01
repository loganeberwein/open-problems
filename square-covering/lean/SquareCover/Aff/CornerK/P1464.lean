import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3900 : run (boxR T) 60 327680 1507328 65536 65536 294912 303104 0x320c39082703830e42039e0c3830e42039c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3901 : run (boxR T) 60 458752 1441792 65536 131072 294912 303104 0x130e04c3908270c3830e4209e0241c38209070824e430e04c39c30e0c390830e7908241c2090782090827082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
