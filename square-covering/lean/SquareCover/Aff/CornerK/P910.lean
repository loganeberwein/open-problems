import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2437 : run (boxR T) 60 2031616 1441792 65536 131072 114688 122880 0x1070e0c9041c383270c84321e0c10780e40e1c202409c900902727904c3832430e0c9c32108780e103870090724041c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2438 : run (boxR T) 60 1703936 1703936 131072 131072 114688 122880 0x3210c3832708421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2439 : run (boxR T) 60 1638400 1966080 65536 131072 114688 122880 0x30e0c3824c30e139070c3830e130c384e41e009c0780e42024c0939c0701e090809304e790c381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
