import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3943 : run (boxR T) 60 1507328 1507328 65536 65536 294912 303104 0x3210708409e01c108790c38304e701c38070e430e0241c0939e038430e09c070e039041c1080e78301e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3944 : run (boxR T) 60 1179648 1835008 131072 262144 294912 303104 0x20c90c80908270e7038240e09e0c830e407041e01c39c30e0c39041c381070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3945 : run (boxR T) 60 1376256 1703936 65536 131072 294912 303104 0x1070e0830e420c9c09079024209c107820c9083270409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
