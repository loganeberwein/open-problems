import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4654 : run (boxR T) 60 983040 1507328 65536 65536 356352 360448 0x90827041e082420c39c2090279041c10782090704e704c38090701e41070e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4655 : run (boxR T) 60 589824 1703936 65536 131072 352256 360448 0x1027041e0824209c20908279082420c39c090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
