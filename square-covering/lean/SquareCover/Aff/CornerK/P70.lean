import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p190 : run (boxS T true false) 60 1769472 2621440 589824 524288 24576 32768 0x13042039e0824209c2090827b0380e420c39c30e0c390c3830e7820c39082708324ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p191 : run (boxS T true false) 60 3538944 2621440 1179648 524288 24576 32768 0x10704e0c3b04c13830ee04c13830ec1304e0c087ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p192 : run (boxS T true false) 60 589824 2621440 589824 524288 32768 40960 0xe0c390c3830e70c138324e0c3b04c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
