import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p239 : run (boxS T true false) 60 4497408 3866624 73728 65536 0 4096 0x30e0c390c3830e70c3830e4321e0c07830420c39e410704e0830e420c9c20c939c10704e0830e420c9c0c939079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p240 : run (boxS T true false) 60 4644864 3735552 73728 65536 0 4096 0x320390c3830e70c3830e4320c9e0c38302039e407041e00e420c39c20c390279c107041e080e420c39c20c393904c879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
