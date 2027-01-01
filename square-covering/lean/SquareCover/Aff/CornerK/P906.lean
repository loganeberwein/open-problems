import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2429 : run (boxR T) 60 1900544 1114112 65536 65536 114688 122880 0x10700c3930c3830e4e4e013830e4c30e0c393830e0c3930c38324039e4c30e0c3930c824e0840c39c10c3830e7939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2430 : run (boxR T) 60 1900544 1245184 65536 65536 114688 122880 0x10c3830e404c39c320904c3830e780c38070e7030e0c39e7010c3830e7030e0c9e03209c079e00c38327021e1c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
