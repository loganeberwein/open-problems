import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3921 : run (boxR T) 60 458752 1638400 65536 65536 299008 303104 0x870824209e0c210827908241c209382090827082409e708241c13820c90827041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3922 : run (boxR T) 60 458752 1769472 65536 65536 294912 299008 0xe0390c380e701c1078301e4103870380e430e0c39e041c0e10c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
