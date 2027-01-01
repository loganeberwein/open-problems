import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3720 : run (boxR T) 60 1245184 2031616 65536 65536 278528 286720 0x30e0c390c380e704c107830e4304e0c39e0382430e039c30e090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3721 : run (boxR T) 60 1441792 1703936 131072 131072 278528 286720 0xe0908270c1078304e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3722 : run (boxR T) 60 1441792 1966080 131072 131072 278528 286720 0x108704209e041c0790c09383084e704209c203908278213082409e430e039070c3830e404e039e0824c0e090c38279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
