import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3171 : run (boxR T) 60 1703936 262144 131072 262144 229376 237568 0x20903827082430e09e009c027830e40827009e082420c39c090830e79c10270409e0c3901c07810830e7040c9e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3172 : run (boxR T) 60 1966080 131072 131072 131072 229376 237568 0x701e0409c027908240e1c2090c827820907080e4209e701c078070e40908270209e08240e09c2090c38279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3173 : run (boxR T) 60 1966080 393216 131072 131072 229376 237568 0x20908270824209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
