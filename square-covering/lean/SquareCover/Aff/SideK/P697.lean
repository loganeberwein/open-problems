import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2010 : run (boxR T) 60 884736 1245184 32768 65536 65536 69632 0x1078240708409e0079e101070241e010879084209c807084209e780384041e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2011 : run (boxR T) 60 819200 1245184 32768 65536 69632 73728 0x104c13827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2012 : run (boxR T) 60 884736 1212416 32768 32768 69632 73728 0x9027208421c9020932704e01c2108278041e42107082409e010879c082409c900907279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
