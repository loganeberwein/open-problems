import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4057 : run (boxR T) 60 458752 1900544 65536 65536 303104 311296 0xe0390c380e70c1078301e4103870380e430e0c39e041c10c380e79e08240e039c301e0c3901c10387807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4058 : run (boxR T) 60 458752 2031616 65536 65536 303104 311296 0x2108270382430e039e04209c2090380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4059 : run (boxR T) 60 655360 1179648 131072 131072 303104 311296 0x20902704e0824209c2090790c380930e704c138107041e40701e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
