import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4788 : run (boxR T) 60 1703936 1835008 131072 262144 360448 368640 0x20c39083270c383041e40e0c1079e082430e01c39c0e0c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4789 : run (boxR T) 60 1966080 1835008 131072 262144 360448 368640 0x10c80e7080e420c39e0c3830e430e041c10279c320901c0781027009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
