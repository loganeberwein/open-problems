import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3180 : run (boxR T) 60 65536 1507328 65536 65536 229376 237568 0x3201c3908132702409e041c10783041e410704e01c1079c32041c390813279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3181 : run (boxR T) 60 196608 1376256 65536 65536 229376 237568 0x10870824209e0c1390c10780e704c382108704e430e0c39e0824209c1304e090c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
