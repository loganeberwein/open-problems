import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1607 : run (boxS T true true) 60 7372800 589824 294912 589824 32768 40960 0x30e0c90c38107041e70c382430e041c1079e0c38070e430e04c139c30e0c390c38130e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1608 : run (boxS T true true) 60 7962624 589824 294912 589824 32768 40960 0x30e0c390c13813041e70c3830e430e04c139e0c38107041e430e04c139c30e041c10790c381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1609 : run (boxS T true true) 60 7667712 1769472 589824 589824 32768 40960 0x107041e0409c1027b041c10781027041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
