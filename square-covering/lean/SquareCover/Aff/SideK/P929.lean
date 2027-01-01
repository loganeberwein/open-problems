import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2684 : run (boxR T) 60 1572864 524288 524288 524288 401408 409600 0x10704e009c07b01c8107041ee04c38c23b0380272c203b8130824209e0b0209c3820930c3830e40e039eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2685 : run (boxR T) 60 262144 1572864 262144 524288 401408 409600 0x210c870e0c843209c3b02e0c8243209c107832090c87041ec320c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
