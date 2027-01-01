import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4437 : run (boxR T) 60 917504 393216 131072 131072 335872 344064 0x30e0c10790c3830e7041c0e0c39080e780e0390270c3830e40e0c39e41070824209e0241c0e03908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4438 : run (boxR T) 60 589824 589824 65536 65536 335872 339968 0x10704209e04209c20907908241c078320c907041e70c3830e4070e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4439 : run (boxR T) 60 589824 589824 65536 65536 339968 344064 0x7041e041c10827904209c38090701e704c3820930e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
