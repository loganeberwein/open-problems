import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4220 : run (boxR T) 60 131072 786432 131072 262144 319488 327680 0x1070e01c39041c381070e70c3830e430e0c39e041c38130e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4221 : run (boxR T) 60 327680 655360 65536 131072 319488 327680 0x2090827041e0824209c107908241c1078209027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4222 : run (boxR T) 60 458752 589824 65536 65536 319488 327680 0x30e0c390c3830e70c824320c39e0c3830e430e0c39c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
