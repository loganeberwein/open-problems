import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p11 : run (boxS T false false) 60 393216 262144 131072 262144 8192 16384 0x8270824209e01c10790c3830e4c30e0c393830e0930c3824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p12 : run (boxS T false false) 60 262144 786432 262144 262144 8192 16384 0x30824209e0c10790c209082783041e70c8324320c9c830e0c390c3830e724320c90c832720c3830e430e0c39c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
