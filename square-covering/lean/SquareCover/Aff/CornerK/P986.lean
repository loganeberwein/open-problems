import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2642 : run (boxR T) 60 262144 1310720 262144 262144 139264 147456 0x30824209e020908279041c209381070841e7038241e041c83241320c9c13b0c38241c30e090783084209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2643 : run (boxR T) 60 131072 1835008 131072 262144 139264 147456 0x320c9070409e0830e40701e0c39c201c07901c078213084e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
