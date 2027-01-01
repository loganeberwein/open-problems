import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2246 : run (boxR T) 60 1736704 1015808 32768 32768 98304 102400 0x720079007240c9c80138702409e7009e0430e09c072102409c83041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2247 : run (boxR T) 60 1802240 983040 32768 65536 98304 102400 0xe104c13830e70c38241304e0c079e0430e09c10c3827904c203938203930c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
