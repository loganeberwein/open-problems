import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4048 : run (boxR T) 60 458752 1769472 65536 65536 303104 307200 0x30e0c390c210827830209e7040e039c30e0c390c830e78103870380e430e0c39e420c90827041e0c380e4209c320c9079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4049 : run (boxR T) 60 458752 1769472 65536 65536 307200 311296 0x30209e0c0790209c209082780870824209e70c380e4209c20c90780e0390830e70c3830e40c9e409304e08241c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
