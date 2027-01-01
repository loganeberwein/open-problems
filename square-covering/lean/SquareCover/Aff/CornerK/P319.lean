import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p874 : run (boxS T true false) 60 5234688 4063232 73728 131072 0 4096 0x107041e0c381304e430e0c39c30e04c1390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p875 : run (boxS T true false) 60 5160960 4063232 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p876 : run (boxS T true false) 60 5382144 3276800 73728 131072 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
