import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3919 : run (boxR T) 60 327680 1769472 65536 65536 299008 303104 0x30e0c390c832703241e0c380e430e0c39c320c9079041c107820c907041e7041c1078107041e410701e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3920 : run (boxR T) 60 458752 1638400 65536 65536 294912 299008 0x30209e0c390209c209082780870824209e70c380e4209c320c90780e0390830e70c3830e409e40930e0824c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
