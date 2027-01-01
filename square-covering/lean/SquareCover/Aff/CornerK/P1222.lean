import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3270 : run (boxR T) 60 393216 655360 131072 131072 245760 253952 0x1070e08421c079082407201c39c102782103827024209e70c3830e4070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3271 : run (boxR T) 60 393216 917504 131072 131072 245760 253952 0x209082720841c1390813270841e041c1078070e410720c39c20c907908241c107820c90704e7041c3810704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
