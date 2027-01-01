import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1867 : run (boxR T) 60 589824 720896 65536 65536 65536 73728 0x1070c38070e43204c39e041c0e03901078041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1868 : run (boxR T) 60 720896 655360 65536 131072 65536 73728 0x1304e041c107908240c39c10c3830e7810c380701e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1869 : run (boxR T) 60 655360 917504 131072 131072 65536 73728 0x4c13901c078702090827813041e430824209e0210879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
