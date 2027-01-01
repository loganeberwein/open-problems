import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2446 : run (boxR T) 60 1638400 1245184 65536 65536 143360 147456 0xc39390704c0e0c0e09393830e0c213907084c3803270e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2447 : run (boxR T) 60 1769472 1179648 65536 131072 139264 147456 0xe00e4c0e0c0e0c00e79393908041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2448 : run (boxR T) 60 1703936 1441792 131072 131072 139264 147456 0xe01079040e0c39c0c3832780c3832701e7041c024e041c9081072783041e4080e70840e0409c39e001e1c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
