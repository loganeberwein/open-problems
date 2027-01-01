import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3124 : run (boxR T) 60 1769472 131072 65536 131072 221184 229376 0x827009e04209c108279080e4320c39c20c390c3830e782090c38270c382430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3125 : run (boxR T) 60 1703936 393216 131072 131072 221184 229376 0x210827084209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3126 : run (boxR T) 60 1900544 131072 65536 131072 221184 229376 0x108270209e0421c10879082430e0c39c210c3830e7820c390c3827082430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
