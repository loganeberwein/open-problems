import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2419 : run (boxR T) 60 1245184 1900544 65536 65536 114688 122880 0x2108708241e0380e4c132041c90279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2420 : run (boxR T) 60 1245184 2031616 65536 65536 114688 118784 0x30e1013830e70c2107801e4209c082409c938210827041c8041e42102720c9e410272024c04c90279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2421 : run (boxR T) 60 1245184 2031616 65536 65536 118784 122880 0x30209e0c2139013804e7024c38320093908270e42024c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2422 : run (boxR T) 60 1441792 1703936 131072 131072 114688 122880 0x107038240e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
