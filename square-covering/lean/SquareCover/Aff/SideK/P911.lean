import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2639 : run (boxR T) 60 524288 1572864 524288 524288 352256 360448 0xe041c07b04c3832e0c82c23b02c20b830e03b0c08278090c3830e70c3830e4320c9eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2640 : run (boxR T) 60 1310720 1572864 262144 524288 352256 360448 0x210870e08421c07b0c3830ee0824209c1078209087041ec30e01c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2641 : run (boxR T) 60 1835008 1572864 262144 524288 352256 360448 0xc07b01078302409ee084c21382c10700e4039e0c09027bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
