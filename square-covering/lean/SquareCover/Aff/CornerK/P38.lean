import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p109 : run (boxS T true false) 60 3981312 131072 147456 131072 8192 16384 0xc393024e0c3830e4c2093930c093830e4e0c380e40c39c20902780e0390c3830e70824209e4c02701e021c3939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p110 : run (boxS T true false) 60 3981312 393216 147456 131072 8192 16384 0xe039c20908278084209e701c38070e41320c39e00209e008279c0e0390c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
