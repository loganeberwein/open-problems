import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4928 : run (boxR T) 60 983040 1441792 65536 131072 376832 385024 0x304e041c390c38130e70c8243209e0c83243209c210790383240e0c9c2090827832090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4929 : run (boxR T) 60 655360 1835008 131072 262144 376832 385024 0x20907041e0c813241c090790c38130e704c1381304e4320c9e0c830e430e0c39c20c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4930 : run (boxR T) 60 851968 1703936 65536 131072 376832 385024 0x32090c827041e041c3908421c10781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
