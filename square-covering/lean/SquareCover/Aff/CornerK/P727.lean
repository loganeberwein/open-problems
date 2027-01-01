import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1940 : run (boxR T) 60 884736 1114112 32768 65536 65536 69632 0x41e103870824209c810702409e4132041c0939e00421e03901c2108278041e790c2090780c138041e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1941 : run (boxR T) 60 851968 1114112 65536 65536 69632 73728 0x907201383041e41c1390327030e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1942 : run (boxR T) 60 819200 1245184 32768 65536 65536 69632 0x41c901072720107801e4107201079c13904c8108720c10790409c8107024e727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
