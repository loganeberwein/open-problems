import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2314 : run (boxR T) 60 2031616 1114112 65536 65536 106496 110592 0x701e0c390c13813084e7021c10878301e4203930c3830e41e0841c0e1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2315 : run (boxR T) 60 1998848 1114112 32768 65536 110592 114688 0x701e0c3903830e70409c830409e413204c09079e08430e0c39c210c3830e7904c203907813080e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2316 : run (boxR T) 60 2064384 1114112 32768 65536 110592 114688 0x30e09070c3824209e0409c10380e790c38304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
