import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2363 : run (boxR T) 60 1769472 1966080 65536 131072 106496 114688 0x10870421e041c39081304e41c204c13907810830e70420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2364 : run (boxR T) 60 1900544 1703936 65536 131072 106496 114688 0x2041c90810727041e041c2090827908107242041c9c381070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2365 : run (boxR T) 60 2031616 1703936 65536 131072 106496 114688 0x107010784041e1e04c139041c041e10c10787830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
