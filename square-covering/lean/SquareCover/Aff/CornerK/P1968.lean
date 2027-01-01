import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5198 : run (boxR T) 60 131072 917504 131072 131072 409600 417792 0x209070824209e084c10827904209c0780870e70209c380870e42090380e7082430e0c39e082430e0c39c0e0390c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5199 : run (boxR T) 60 393216 655360 131072 131072 409600 417792 0x3041e041c10790c1078100e704209e7041c10781070380e41e4102700e40e0c39e040e039c0e0c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
