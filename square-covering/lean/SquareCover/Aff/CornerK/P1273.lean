import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3403 : run (boxR T) 60 393216 1966080 131072 131072 253952 262144 0xe090c07830e701c078301e41070409e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3404 : run (boxR T) 60 589824 1114112 65536 65536 253952 258048 0x20908270c082780209e408270824209e0209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3405 : run (boxR T) 60 589824 1114112 65536 65536 258048 262144 0xe03908270c103827830209e408270380e430e0c9e0209c0e090c8279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3406 : run (boxR T) 60 589824 1245184 65536 65536 253952 262144 0x90380e708240e0c9e03824209c20c90c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
