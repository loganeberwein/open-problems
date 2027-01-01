import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p90 : run (boxS T true false) 60 3981312 131072 147456 131072 4096 8192 0xe0390c8327082409e030e0c39c209082790c3830e4c30e0c393830e0c3930c38324e7041c1382090704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p91 : run (boxS T true false) 60 3981312 393216 147456 131072 0 8192 0x8278021e70380e41070e0241c1079e0409c01e10209c10827808270824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
