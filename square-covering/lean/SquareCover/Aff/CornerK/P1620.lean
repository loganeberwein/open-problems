import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4292 : run (boxR T) 60 458752 1900544 65536 65536 323584 327680 0x8270824209e0c2108279041c13820907024e70824c382090827024e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4293 : run (boxR T) 60 458752 2031616 65536 65536 319488 323584 0xe090380e70c078301e4070380e420c39e01c10c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4294 : run (boxR T) 60 458752 2031616 65536 65536 323584 327680 0x30e0c390c380e704c1080e783040e1e42108270824209e0209c203908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
