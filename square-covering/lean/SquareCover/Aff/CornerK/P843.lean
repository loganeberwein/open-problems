import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2249 : run (boxR T) 60 1966080 393216 131072 131072 98304 106496 0xe101c07830e70c21380c3930c3830e4e407041e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2250 : run (boxR T) 60 1703936 655360 131072 131072 98304 106496 0x3210c870e0c321041c8790c84103270e01c10279c0c380727801c87041c8410721e70107240c8720c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2251 : run (boxR T) 60 1638400 917504 65536 131072 98304 106496 0x701e01c39070c3830e404c39e0c38241304e04c39c0c380701e790809070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
