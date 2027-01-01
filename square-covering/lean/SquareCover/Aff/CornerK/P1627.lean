import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4312 : run (boxR T) 60 1900544 1179648 65536 131072 319488 327680 0x908270409e0c80e4320c39c0902790c83243201c39c20908278070e0c0790409c07807041e708324320c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4313 : run (boxR T) 60 2031616 1114112 65536 65536 319488 327680 0x3041e0c13901380e704c3821087041e430e0c139e0c382420c39c301e0c3904c107830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
