import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2624 : run (boxR T) 60 524288 1572864 524288 524288 327680 335872 0x1304e0c07b04c3830ee0c382c323b0c1382c1304e03b820090827b0209c209082780e03908270eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2625 : run (boxR T) 60 1572864 1572864 524288 524288 327680 335872 0x1070e08421c3b0c3832e08421c38210827041ec320c3bb04c1078304ec10704e0c3b820b082ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
