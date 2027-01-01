import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3250 : run (boxR T) 60 196608 1703936 65536 131072 237568 245760 0x30e0c390c383270c824209e0380e4320c9c108790c380e430e0c39c30e0c390c3830e78209038270c380e430e01c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3251 : run (boxR T) 60 65536 1966080 65536 131072 237568 245760 0x30e0c390c383270c840e1e0380e4320c9c108790c824209c30e0390c3830e7810870380e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
