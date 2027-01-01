import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3741 : run (boxR T) 60 589824 851968 65536 65536 286720 294912 0x30e0c390c3830e701c38070e430e039e0380e430e0c39c130e04c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3742 : run (boxR T) 60 589824 983040 65536 65536 286720 294912 0x1080e70380e430e0c39e040e039c0e03901c3807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3743 : run (boxR T) 60 720896 917504 65536 131072 286720 294912 0x20c907024209e0c3830e409c2090827904209c0e090380e78108708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
