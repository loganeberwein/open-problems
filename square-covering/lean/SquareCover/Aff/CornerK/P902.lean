import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2415 : run (boxR T) 60 1441792 1179648 131072 131072 114688 122880 0x1e10c3824130e0c39c3210c3830e780c3830e70430e0c39e7041c807041e4090c3830e703209e084320c39c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2416 : run (boxR T) 60 1441792 1441792 131072 131072 114688 122880 0x1308240e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2417 : run (boxR T) 60 1179648 1703936 131072 131072 114688 122880 0x1070e0c1390c832708241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2418 : run (boxR T) 60 1114112 1966080 65536 131072 114688 122880 0x30e0c39070c383084e41e0c382420c39c30e10830e790c81304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
