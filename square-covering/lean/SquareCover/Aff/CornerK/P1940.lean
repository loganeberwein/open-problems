import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5128 : run (boxR T) 60 196608 720896 65536 65536 401408 405504 0x301e0c07908240e039c2090780e090c832708241e701c138108704e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5129 : run (boxR T) 60 196608 720896 65536 65536 405504 409600 0x30e0c390c2090278209070824321e70c078070e420930e084c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
