import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4874 : run (boxR T) 60 1638400 1179648 65536 131072 368640 376832 0x9080e7082430e0c39e08243209c0e0c390c382790c3830e40e09c070e0c3901c209078301e780e09070c8240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4875 : run (boxR T) 60 1769472 1179648 65536 131072 368640 376832 0x90830e702420c39e0830e40e09c20c390c382790c382421c0e039087813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
