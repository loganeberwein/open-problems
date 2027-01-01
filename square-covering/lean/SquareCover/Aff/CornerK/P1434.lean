import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3825 : run (boxR T) 60 1179648 1703936 131072 131072 286720 294912 0xc9027024e041c383041e4320139c0e0c139083279041c3832039080e70241e704c3820c907041e4301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3826 : run (boxR T) 60 1114112 1966080 65536 131072 286720 294912 0x30e02409c10790c81070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3827 : run (boxR T) 60 1245184 1900544 65536 65536 286720 294912 0x3201c90c80930e704209e04209c38087041e420390702409e0824c320908279c20c90c80270e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
