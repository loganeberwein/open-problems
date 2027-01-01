import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3445 : run (boxR T) 60 622592 983040 32768 65536 262144 266240 0x870824209e0c210827908240e09c2090382782108270380e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3446 : run (boxR T) 60 557056 983040 32768 65536 266240 270336 0x2090380e708241e08240e039c2090790c83241c38320c9070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3447 : run (boxR T) 60 622592 983040 32768 65536 266240 270336 0x2090827082409e0209c20908279082409c2090380e78209082708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
