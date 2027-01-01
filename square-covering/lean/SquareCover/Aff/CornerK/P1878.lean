import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4960 : run (boxR T) 60 1638400 1114112 65536 65536 380928 385024 0xe007904c13807041e70c38070e430e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4961 : run (boxR T) 60 1638400 1245184 65536 65536 376832 385024 0x1070430e039e04209c09080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4962 : run (boxR T) 60 1769472 1179648 65536 131072 376832 385024 0x701e0409c107902420c9c090380e7820c390c3827082430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4963 : run (boxR T) 60 1703936 1441792 131072 131072 376832 385024 0x20903830e7080e430e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
