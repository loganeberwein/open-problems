import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5244 : run (boxR T) 60 917504 1835008 131072 262144 409600 417792 0x30e04c1390c380e70c38070e430e041c1079e0c382430e039c30e0390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5245 : run (boxR T) 60 1310720 1310720 262144 262144 409600 417792 0x907041e0824209c10827b0409c0e0c3902780902702409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5246 : run (boxR T) 60 1179648 1835008 131072 262144 409600 417792 0x708241e01c2102790c81304e70824c1382090270824e420c9e0c830e40e0c39c0e090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
