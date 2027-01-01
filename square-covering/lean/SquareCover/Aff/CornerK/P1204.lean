import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3222 : run (boxR T) 60 589824 917504 65536 131072 237568 245760 0xe0390c13830e704c83241e0380e430e0c9c3210790c83241c0e0390c3830e78320907038430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3223 : run (boxR T) 60 720896 917504 65536 131072 237568 245760 0x301e0c027901c0e0390c3830e7830380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3224 : run (boxR T) 60 917504 786432 131072 262144 237568 245760 0x1082708240e039e0382430e0c39c301e0c3901c0e0390c3830e7830380e430e0c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
