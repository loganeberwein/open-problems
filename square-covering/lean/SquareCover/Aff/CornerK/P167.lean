import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p445 : run (boxS T true false) 60 6488064 524288 589824 524288 40960 49152 0xe0390701e0824c9021304e701c078404c139e301c078404c2139c0701e100e130c384e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p446 : run (boxS T true false) 60 7667712 524288 589824 524288 40960 49152 0x21030e7038240c39e303840c0e03939c00782708400e70e0c39e0209c10c3830e79013024e0c13930c384e78e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
