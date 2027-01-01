import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2345 : run (boxR T) 60 1114112 2031616 65536 65536 106496 114688 0xc9013272038242039c90832090072727041e08421c209027807084209e40e09082720421c2090c8279c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2346 : run (boxR T) 60 1245184 1900544 65536 65536 106496 114688 0x20c39038701c102783080e41e413204c209079e020c39c08409e100278304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
