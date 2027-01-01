import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3182 : run (boxR T) 60 196608 1507328 65536 65536 229376 237568 0xe10c210878301e7041c107807041e40902704e08421c1079e040e1c30e03901c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3183 : run (boxR T) 60 327680 1179648 65536 131072 229376 237568 0x30e0c39080e70c3830e4304e0c39e08240e039c2090c3830e7908240e039c090c3878209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
