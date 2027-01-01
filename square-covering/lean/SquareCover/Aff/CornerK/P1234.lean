import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3299 : run (boxR T) 60 1966080 393216 131072 131072 245760 253952 0x13024e01c02790830e7024c090780270420c39e40e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3300 : run (boxR T) 60 1703936 786432 131072 262144 245760 253952 0x2090c382708243209e0c3830e407021e0c39c30e0c9021c1087830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3301 : run (boxR T) 60 1966080 786432 131072 262144 245760 253952 0x2090c3827082430e09e0c3830e40701e0c39c30e0c3901c07830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
