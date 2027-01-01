import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2920 : run (boxR T) 60 262144 1835008 262144 262144 180224 188416 0x10704209e04209c0e090827b08241c3810704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2921 : run (boxR T) 60 589824 1179648 65536 131072 180224 188416 0x4c07830e7030e0c9e030e0c39c08790421c039078303830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2922 : run (boxR T) 60 720896 1114112 65536 65536 180224 188416 0x3210c8270421e041c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2923 : run (boxR T) 60 720896 1245184 65536 65536 180224 184320 0xc82701e01c3900e0c938093084e70c84130e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
