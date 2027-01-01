import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2303 : run (boxR T) 60 1441792 655360 131072 131072 106496 114688 0x30e09030e0c39c0c3832780c872704c8107240c872041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2304 : run (boxR T) 60 1376256 917504 65536 131072 106496 114688 0x301e0c3908270c83241e038404e0c39c320904c3830e790841c810702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2305 : run (boxR T) 60 1507328 917504 65536 131072 106496 114688 0xe0c3930c3830e41e0c3830e4c30e0900e790c1078327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
