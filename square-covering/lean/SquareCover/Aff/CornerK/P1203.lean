import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3219 : run (boxR T) 60 983040 393216 65536 131072 237568 245760 0x301e0c390841c0e00279038304e7808700780e4130824e021c2139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3220 : run (boxR T) 60 589824 655360 65536 131072 237568 245760 0xe0390c3830e70c83241e038430e09c3209082790c8324c38320908270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3221 : run (boxR T) 60 720896 655360 65536 131072 237568 245760 0xe0390c3830e70c83241e0380e430e0c39c320c90790c83241c0e0390c3830e78320c907040e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
