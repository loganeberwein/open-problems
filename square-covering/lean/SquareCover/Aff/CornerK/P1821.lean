import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4814 : run (boxR T) 60 1966080 262144 131072 262144 368640 376832 0x1304e04c090790c3830e70241c0e039078209070c38304e41e430e0c139e0830e420c39c20c390830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4815 : run (boxR T) 60 1703936 655360 131072 131072 368640 376832 0x107041e041c1079040721c1078107041e701c3830e41070e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
