import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4943 : run (boxR T) 60 1376256 1179648 65536 131072 376832 385024 0x90827024209e0c8070e4320c39c20c90830e79082420c9c2090827830e0c390c38130e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4944 : run (boxR T) 60 1507328 1114112 65536 65536 376832 385024 0x20c90830e7082420c39e041c1380908270241e40701e0241c139c30e041c0790c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
