import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2616 : run (boxR T) 60 524288 1572864 524288 524288 311296 319488 0x130e04c13b0c8070ee0382c30e0cbb04c3830ec30e0c0827b82009c2090827b04209c2090878320c930eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2617 : run (boxR T) 60 1572864 1572864 524288 524288 311296 319488 0xe0c3b0c381304ee0c380701ec30e041c07bb0c38093024ec30e04c13b8320cb08ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
