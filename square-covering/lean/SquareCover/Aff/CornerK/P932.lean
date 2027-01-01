import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2498 : run (boxR T) 60 1245184 1966080 65536 131072 122880 131072 0x102701e0c830241e4032701e04c139c090c3827908130e4209c20c39078132090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2499 : run (boxR T) 60 1441792 1703936 131072 131072 122880 131072 0x30e0903827041c2090783041e41070e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2500 : run (boxR T) 60 1376256 1966080 65536 131072 122880 131072 0x2701e02430e1c090c02782790830e421c30e0c09390c82781308421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
