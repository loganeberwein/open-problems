import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3852 : run (boxR T) 60 851968 458752 65536 65536 294912 303104 0x30e0390c3830e70c1078301e4070e01c39e0380e430e0c39c301e0c0790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3853 : run (boxR T) 60 983040 393216 65536 131072 294912 303104 0x1070824209e041c209082790824209c0e0390c3830e7820908270380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3854 : run (boxR T) 60 589824 589824 65536 65536 294912 303104 0x30e0c390c383270c824209e0c383243209c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
