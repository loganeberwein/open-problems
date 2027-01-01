import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1890 : run (boxR T) 60 1114112 720896 65536 65536 65536 73728 0x108327040e1e08421c10279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1891 : run (boxR T) 60 1245184 589824 65536 65536 65536 69632 0x30e0c3930c3830e4e0840c39c21030e79070c07830e4c0701e0c390782104c13830e708430e0c39e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1892 : run (boxR T) 60 1245184 589824 65536 65536 69632 73728 0x30e00e4c0c393907041c3804e0c39304c3830e41e4107201079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
