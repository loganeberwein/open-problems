import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2059 : run (boxR T) 60 1441792 1310720 131072 262144 73728 81920 0x10827009027840240c39e09e0c38213084e430e0c39c302409e084c21390c09027830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2060 : run (boxR T) 60 1310720 1835008 262144 262144 73728 81920 0x1070090278402409e1e041c02409e100902787b081070e42041c39c209080e782041c3908210870e700780e4304e0079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
