import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p437 : run (boxS T true false) 60 5308416 524288 589824 524288 32768 40960 0x104c13808700e1e7041304e030e1c0c3879e3041304e030e1c0c3879c104c1380c387030e1e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p438 : run (boxS T true false) 60 6488064 524288 589824 524288 32768 40960 0x209320824c904c1380c387021e7041304e01c079e3041304e01c079c104c1380701e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p439 : run (boxS T true false) 60 7372800 262144 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
