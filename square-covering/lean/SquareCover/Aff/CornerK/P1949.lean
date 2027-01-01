import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5151 : run (boxR T) 60 1441792 917504 131072 131072 401408 409600 0x320c901c078070e703824320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5152 : run (boxR T) 60 1703936 131072 131072 131072 401408 409600 0x209070380e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5153 : run (boxR T) 60 1703936 393216 131072 131072 401408 409600 0x30e0c390870c3830e421e0841c2107904c13830e70c3832421c30e09087820907082409e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
