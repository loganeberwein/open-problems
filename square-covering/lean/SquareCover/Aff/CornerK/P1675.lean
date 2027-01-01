import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4435 : run (boxR T) 60 720896 458752 65536 65536 335872 344064 0x301e0c0790c138304e7041c1381070824e430e0c39e0c07807041e41304e041c2139c10270e0421c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4436 : run (boxR T) 60 917504 131072 131072 131072 335872 344064 0x30e0c3903830e7041c38130e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
