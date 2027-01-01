import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2463 : run (boxR T) 60 1769472 720896 65536 65536 122880 126976 0xc3830e4209c30e10827803830e7030e0c39e7008270209e030e0c39c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2464 : run (boxR T) 60 1769472 720896 65536 65536 126976 131072 0xc078072700721e10c3830e4c30e0c393830e0c3930c3830e41e70430e0c3930c3830e41e0c3830e41c30e10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2465 : run (boxR T) 60 1703936 917504 131072 131072 122880 131072 0x210c87041e0c390c8421c107830e70c38243209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
