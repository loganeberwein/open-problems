import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2308 : run (boxR T) 60 1507328 1966080 65536 131072 106496 114688 0x21021c07827021e021c0790c38210704e4c30e04c1393830e0904c380701e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2309 : run (boxR T) 60 1703936 1310720 131072 262144 106496 114688 0x9027041e032410c3830e7030e09e04320c9c079c101c07830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2310 : run (boxR T) 60 1867776 1114112 32768 65536 106496 110592 0x10272021c10279010272404c9c3830409e03904c0c90781304e70102724202409c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
