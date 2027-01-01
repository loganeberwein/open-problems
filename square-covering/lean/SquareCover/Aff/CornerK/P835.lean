import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2225 : run (boxR T) 60 655360 262144 131072 262144 98304 106496 0x10c3830e7082430e01c39e04209c20390c827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2226 : run (boxR T) 60 917504 262144 131072 262144 98304 106496 0x7041e00790c20938130841e7041c810704e409304e0824209c139e041c38041e41082704e0421c108279c01c90c830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
