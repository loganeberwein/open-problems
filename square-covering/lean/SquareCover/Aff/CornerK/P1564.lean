import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4151 : run (boxR T) 60 1900544 589824 65536 65536 311296 319488 0x30e0c390c3827041c3830e4130e0c39e0824209c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4152 : run (boxR T) 60 1900544 720896 65536 65536 311296 319488 0x30e0c390c3830e7041c3830e41070e0c39e0824209c0e0908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4153 : run (boxR T) 60 2031616 655360 65536 131072 311296 319488 0x20908270c380e430e0c39e084209c209082790382430e09c30e090c3827820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
