import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p852 : run (boxS T true false) 60 4792320 3604480 73728 65536 0 4096 0x203903830e70c3830e430e0c9e0c38301e407041e020c39c20c3903279c07041e0420c39c20c39027904c80c93279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p853 : run (boxS T true false) 60 4939776 3473408 73728 65536 0 4096 0x203903830e703830e430e0c39e0c3830e4301e0039c203903279c07041e02039c20390327904c380c93279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
