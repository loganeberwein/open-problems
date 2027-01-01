import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2007 : run (boxR T) 60 884736 1146880 32768 32768 65536 69632 0x841e1013870824209c810702409e4093208241c0c939e008421e0079041c209080e78041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2008 : run (boxR T) 60 851968 1114112 65536 65536 69632 73728 0x9027200938308241e4209c13901327030e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2009 : run (boxR T) 60 819200 1245184 32768 65536 65536 69632 0x41c9009072720c107801e41072010879c13904c821087201c1027902409c81087024e727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
