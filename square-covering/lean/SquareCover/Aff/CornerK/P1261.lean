import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3372 : run (boxR T) 60 1441792 917504 131072 131072 253952 262144 0x32090c3832708243209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3373 : run (boxR T) 60 1703936 262144 131072 262144 253952 262144 0xe04c13908270c381304e4209e0c3832410701e01c079c20901c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3374 : run (boxR T) 60 1966080 131072 131072 131072 253952 262144 0x102701e041c079082408270e0209c9c210827820901c07810701e70824209e701c38070e410827041e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3375 : run (boxR T) 60 1966080 393216 131072 131072 253952 262144 0x20c390c383270830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
