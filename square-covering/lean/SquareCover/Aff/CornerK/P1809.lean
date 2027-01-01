import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4783 : run (boxR T) 60 1638400 1441792 65536 131072 360448 368640 0x108270209e0420c9c107900e4209c30e0c390827830e090270c380e40e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4784 : run (boxR T) 60 1769472 1441792 65536 131072 360448 368640 0x1070409e08240e0c39c210c830e7902430e0c9c090827830e090c8270c8241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4785 : run (boxR T) 60 1966080 1179648 131072 131072 360448 368640 0x30e090870c382421e0841c13904c13830e708241c0e090781304e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
