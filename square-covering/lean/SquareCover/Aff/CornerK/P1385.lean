import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3703 : run (boxR T) 60 917504 1179648 131072 131072 278528 286720 0x10c3870321e024209c1390241c0938090830e70409e70c3830e413041e041c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3704 : run (boxR T) 60 917504 1441792 131072 131072 278528 286720 0x1070e04c39041c38107041e70c8304e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3705 : run (boxR T) 60 655360 1703936 131072 131072 278528 286720 0x1070e041c10790c38130e70c1078301e410704209e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
