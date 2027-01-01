import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3243 : run (boxR T) 60 458752 1114112 65536 65536 237568 245760 0x1320c390870c13830e430e0c39e038241c30e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3244 : run (boxR T) 60 458752 1245184 65536 65536 237568 245760 0x1e0c10790c2138304e704c0938130824e407021e0c39e0c07830e430e0c9c1304e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3245 : run (boxR T) 60 327680 1376256 65536 65536 237568 241664 0x30e09038701c108278301e421087032409e0c0e1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
