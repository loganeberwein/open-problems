import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2401 : run (boxR T) 60 327680 2031616 65536 65536 114688 122880 0x30e1070c2090c3827803824209e40824209e020908279e0c38409c30824209e020908279020908780841e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2402 : run (boxR T) 60 458752 1966080 65536 131072 114688 122880 0x30e0930c38241e0c38409c30e102790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2403 : run (boxR T) 60 786432 1310720 262144 262144 114688 122880 0x103870c824320c39e08240701e039c209027b041c0781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2404 : run (boxR T) 60 655360 1703936 131072 131072 114688 122880 0x10720241c903270841e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
