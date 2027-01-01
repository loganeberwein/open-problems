import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3358 : run (boxR T) 60 557056 983040 32768 65536 258048 262144 0xe0390c383270c824e03824320c9c209082790c824c382090270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3359 : run (boxR T) 60 622592 983040 32768 65536 258048 262144 0x30209e0082790209c0e0390c38327808270380e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3360 : run (boxR T) 60 720896 851968 65536 65536 253952 258048 0x1082700827804209e4108270824209e0421c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
