import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2663 : run (boxR T) 60 262144 786432 262144 262144 385024 393216 0x8270039e0c380e430e0c139c07021e01c390824c3820930e7b0380e4301e0c39c0701e0c3904c878320c90c38327041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2664 : run (boxR T) 60 786432 524288 262144 524288 385024 393216 0x3902703824209e041c21087b0421c108783024ee0c1380c87041ec082708240e09e08241c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
