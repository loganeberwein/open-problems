import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4403 : run (boxR T) 60 1245184 1966080 65536 131072 327680 335872 0x20c390c3827032430e09e041c1381304e420c9c30e0908790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4404 : run (boxR T) 60 1441792 1703936 131072 131072 327680 335872 0x1304e0c39083270c381324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4405 : run (boxR T) 60 1376256 1966080 65536 131072 327680 335872 0xe0c3901c3830e70c38301e430e04c9e0c38240e1c30421e0c390c380e790c80e4c107821070824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
