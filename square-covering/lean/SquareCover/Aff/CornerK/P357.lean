import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p975 : run (boxS T true false) 60 8183808 4063232 73728 131072 0 4096 0x1304e0c3830e40c39c0c39030e790c380c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p976 : run (boxS T true false) 60 8110080 4063232 147456 131072 4096 8192 0x30e0c39030e70c3830e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p977 : run (boxS T true false) 60 8331264 3276800 73728 131072 0 4096 0x20c390830e70e0c81070e432041c39c0c39030e790830e420c39c3832041c390c81070e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
