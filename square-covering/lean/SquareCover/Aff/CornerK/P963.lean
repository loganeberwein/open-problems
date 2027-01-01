import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2581 : run (boxR T) 60 1507328 1703936 65536 131072 131072 139264 0x2009c027904c138708027009e41304e09e0841c2107904c2108783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2582 : run (boxR T) 60 1441792 1966080 131072 131072 131072 139264 0x30e01c0790409c10278090c3830e702420c39e70c830e40701e040e0c39c10830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2583 : run (boxR T) 60 1638400 1114112 65536 65536 131072 139264 0x32090c827041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
