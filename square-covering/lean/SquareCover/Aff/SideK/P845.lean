import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2441 : run (boxR T) 60 1507328 1703936 65536 131072 139264 147456 0xe00079c0802701e79024070e04c139c090827830421e0390c380e70c382130e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2442 : run (boxR T) 60 1441792 1966080 131072 131072 139264 147456 0x70409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2443 : run (boxR T) 60 1638400 1114112 65536 65536 139264 147456 0x41e08421c9 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2444 : run (boxR T) 60 1605632 1245184 32768 65536 139264 143360 0xe7021e0321c930c840c39e040e0c39c0c8793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2445 : run (boxR T) 60 1671168 1245184 32768 65536 139264 143360 0xe0c3930c209381300c39e4e0c00e78038327021e4c0c38701e1004e79087 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
