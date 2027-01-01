import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4933 : run (boxR T) 60 851968 1966080 65536 131072 376832 385024 0x704e00790c3830e70c38130e40c9e0430e0c139c1304e01c1390c830e790c83243209c1078320c390704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4934 : run (boxR T) 60 983040 1900544 65536 65536 376832 380928 0x1070e0c39041c13830e70c380e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
