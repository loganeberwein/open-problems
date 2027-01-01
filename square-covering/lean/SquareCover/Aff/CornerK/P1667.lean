import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4412 : run (boxR T) 60 1703936 1703936 131072 131072 327680 335872 0x130e04c390c07832701c10780e410704e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4413 : run (boxR T) 60 1638400 1966080 65536 131072 327680 335872 0x20c3908702421e0c380907024e420c9c30e0c907904c13830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4414 : run (boxR T) 60 1769472 1966080 65536 131072 327680 335872 0x90c3827024209e0c381304e409c204c1390830e790841c107820907024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
