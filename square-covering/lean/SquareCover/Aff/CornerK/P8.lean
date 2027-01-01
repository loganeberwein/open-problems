import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p19 : run (boxS T false false) 60 524288 524288 524288 524288 32768 40960 0xe0390c380701e70c83041e43201c108279e32 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p20 : run (boxS T false false) 60 524288 524288 524288 524288 40960 49152 0x30e0c3901304e70107240824c9e32 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p21 : run (boxS T false false) 60 524288 524288 524288 524288 49152 57344 0x13201c10793232 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p22 : run (boxS T false false) 60 524288 524288 524288 524288 57344 65536 0x4c93232 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p23 : run (boxS T false false) 60 131072 1179648 131072 131072 0 8192 0x30e0390c380e7041c832410720c9e0380e40e039c30824209e0c0e0390380e790c2090827830380e40e039e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
