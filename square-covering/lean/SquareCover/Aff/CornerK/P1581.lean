import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4192 : run (boxR T) 60 1310720 1310720 262144 262144 311296 319488 0x30e0c390c3830e70c832420c9e0c81070e4320c39c090827b0241c09078209082704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4193 : run (boxR T) 60 1179648 1703936 131072 131072 311296 319488 0x10704e08409c10790c830e70c38070e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4194 : run (boxR T) 60 1179648 1966080 131072 131072 311296 319488 0x704209e0c139041c2090827807084e70c380e430e09c320c90782107041e4130e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
