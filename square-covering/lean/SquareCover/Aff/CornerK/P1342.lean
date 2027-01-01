import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3594 : run (boxR T) 60 589824 1114112 65536 65536 270336 274432 0x1e0c079084209c0908278070824209e7041c3810704e4070209e08241c09080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3595 : run (boxR T) 60 589824 1114112 65536 65536 274432 278528 0x7041e0107904209c138090827041e704c381070e430209e0c08279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3596 : run (boxR T) 60 589824 1245184 65536 65536 270336 278528 0x103870c078041e40704e01c1079e0409c01e101c107807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
