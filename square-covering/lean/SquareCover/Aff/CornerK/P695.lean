import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1857 : run (boxR T) 60 393216 917504 131072 131072 65536 73728 0x204c90272041c1380241e420c9c13902090827270241c80e039082703241e409082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1858 : run (boxR T) 60 589824 131072 65536 131072 65536 73728 0x2090c3830e7020c39e082430e0c079c2090c38070e79082430e01c39c3820901c078301e70e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
