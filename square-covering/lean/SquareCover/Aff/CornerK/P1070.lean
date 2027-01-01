import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2862 : run (boxR T) 60 1310720 262144 262144 262144 172032 180224 0x13041e021c107b0824209c0e0c10790383041e78090270383041e40e0c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2863 : run (boxR T) 60 1179648 655360 131072 131072 172032 180224 0x2039080e70c38302409e40e0c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2864 : run (boxR T) 60 1114112 851968 65536 65536 172032 180224 0x3930381301e4039e0c3830039e40c139c02700e0c9e021c390c0938203930c138130e409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2865 : run (boxR T) 60 1114112 983040 65536 65536 172032 180224 0x387041e041c0e039080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
