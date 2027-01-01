import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3028 : run (boxR T) 60 458752 917504 65536 131072 204800 212992 0x209083270824209e080e42039c0e0c3903830e79082409c0e0c139082780e0c079080e70c027800e70321e40e04c0e139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3029 : run (boxR T) 60 655360 262144 131072 262144 204800 212992 0xe009c07904c3832130e70c13807041e40827041e0c2139e008782408704e039c130e04c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
