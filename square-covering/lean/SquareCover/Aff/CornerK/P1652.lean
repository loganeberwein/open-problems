import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4374 : run (boxR T) 60 393216 1179648 131072 131072 327680 335872 0x30e0c39041c10827810704209e701c0780701e41082708240e039e04209c2090c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4375 : run (boxR T) 60 393216 1441792 131072 131072 327680 335872 0x107041e041c107904c13810704e7041c1078107041e4130e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
