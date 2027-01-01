import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3349 : run (boxR T) 60 589824 655360 65536 131072 253952 262144 0x320c90c8270824209e0c820930e4072039c2090832790832409c090781301e0c1079038304e70c383242024c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3350 : run (boxR T) 60 720896 589824 65536 65536 253952 258048 0x1e0c90c3804e70c38324320c9e082401e1c2090c8279083241c830e0139083270c8324e70c3820932420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
