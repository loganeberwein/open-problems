import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4203 : run (boxR T) 60 1638400 1703936 65536 131072 311296 319488 0x20c3907083241e0c3824204c39c30e090830e790c380907024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4204 : run (boxR T) 60 1769472 1703936 65536 131072 311296 319488 0x3204c390270830e41e041c07830e430e04c39c070e0c390c3810704e79041c382090870830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4205 : run (boxR T) 60 1638400 1966080 65536 131072 311296 319488 0x209070e082409c10790430e09c10c38278090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
