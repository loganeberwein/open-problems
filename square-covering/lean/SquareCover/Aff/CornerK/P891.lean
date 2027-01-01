import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2383 : run (boxR T) 60 1769472 655360 65536 131072 114688 122880 0x30e0c39c0c3878072700721e104c138093024e4c1304e024c09393820c39308324e0c841c0793084c380701e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2384 : run (boxR T) 60 1703936 917504 131072 131072 114688 122880 0x3210c87080e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2385 : run (boxR T) 60 1900544 589824 65536 65536 114688 122880 0x1301304e4e024c2093820c3930c3830e4e4c20930824e0c3830e4c30e0c907939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
