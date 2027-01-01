import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p327 : run (boxS T true false) 60 7815168 393216 147456 131072 0 8192 0x30e0241c10790c813270c841e0380e420c39c20c393830e01c10790c38130e70c381324e40c39c0c39030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p328 : run (boxS T true false) 60 8036352 131072 73728 131072 0 4096 0x20c9320c3901c078030e700c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p329 : run (boxS T true false) 60 8183808 131072 73728 131072 0 4096 0x90830e70830e420c9e038301e430e041c139c30e04c390c8790c83241c078320c9030e700c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
