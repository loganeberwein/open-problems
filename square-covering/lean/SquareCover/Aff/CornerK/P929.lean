import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2487 : run (boxR T) 60 786432 1310720 262144 262144 122880 131072 0xe039082708240c9e082407201c079c07b041c107830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2488 : run (boxR T) 60 655360 1703936 131072 131072 122880 131072 0x2107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2489 : run (boxR T) 60 655360 1966080 131072 131072 122880 131072 0x90270e0c81304e40327009e0824c139c101c078279030e4c0c39382090704e70c3801c387030e1e40c393030e4e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2490 : run (boxR T) 60 917504 1703936 131072 131072 122880 131072 0x21038704c138304e432039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
