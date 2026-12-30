import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S26

theorem a0 : check frOps (angleData 167267 5000000 937 45000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 66959 2000000 353 11250000) = true := by decide +kernel
theorem a2 : check frOps (angleData 335093 10000000 127 4500000) = true := by decide +kernel
theorem a3 : check frOps (angleData 335361 10000000 571 22500000) = true := by decide +kernel
theorem a4 : check frOps (angleData 167801 5000000 1027 45000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 20993 625000 1547 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 168107 5000000 1387 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 336507 10000000 1 36000) = true := by decide +kernel
theorem a8 : check frOps (angleData 336771 10000000 563 22500000) = true := by decide +kernel
theorem a9 : check frOps (angleData 21063 625000 1007 45000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 42161 1250000 1513 45000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 42201 1250000 1367 45000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 42237 1250000 49 1800000) = true := by decide +kernel
theorem a13 : check frOps (angleData 67631 2000000 553 22500000) = true := by decide +kernel
theorem a14 : check frOps (angleData 84597 2500000 991 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 42333 1250000 1493 45000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 338979 10000000 671 22500000) = true := by decide +kernel
theorem a17 : check frOps (angleData 169631 5000000 241 9000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 84879 2500000 1081 45000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 10617 312500 971 45000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 170007 5000000 1459 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 170161 5000000 1313 45000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 340599 10000000 59 2250000) = true := by decide +kernel
theorem a23 : check frOps (angleData 21303 625000 1061 45000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 42643 1250000 1603 45000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 170741 5000000 1439 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 170893 5000000 1297 45000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 342059 10000000 29 1125000) = true := by decide +kernel
theorem a28 : check frOps (angleData 10697 312500 209 9000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 68519 2000000 787 22500000) = true := by decide +kernel
theorem a30 : check frOps (angleData 342927 10000000 707 22500000) = true := by decide +kernel
theorem a31 : check frOps (angleData 13729 400000 317 11250000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(167267, 5000000, 937, 45000000),
   (66959, 2000000, 353, 11250000),
   (335093, 10000000, 127, 4500000),
   (335361, 10000000, 571, 22500000),
   (167801, 5000000, 1027, 45000000),
   (20993, 625000, 1547, 45000000),
   (168107, 5000000, 1387, 45000000),
   (336507, 10000000, 1, 36000),
   (336771, 10000000, 563, 22500000),
   (21063, 625000, 1007, 45000000),
   (42161, 1250000, 1513, 45000000),
   (42201, 1250000, 1367, 45000000),
   (42237, 1250000, 49, 1800000),
   (67631, 2000000, 553, 22500000),
   (84597, 2500000, 991, 45000000),
   (42333, 1250000, 1493, 45000000),
   (338979, 10000000, 671, 22500000),
   (169631, 5000000, 241, 9000000),
   (84879, 2500000, 1081, 45000000),
   (10617, 312500, 971, 45000000),
   (170007, 5000000, 1459, 45000000),
   (170161, 5000000, 1313, 45000000),
   (340599, 10000000, 59, 2250000),
   (21303, 625000, 1061, 45000000),
   (42643, 1250000, 1603, 45000000),
   (170741, 5000000, 1439, 45000000),
   (170893, 5000000, 1297, 45000000),
   (342059, 10000000, 29, 1125000),
   (10697, 312500, 209, 9000000),
   (68519, 2000000, 787, 22500000),
   (342927, 10000000, 707, 22500000),
   (13729, 400000, 317, 11250000)]

theorem ok : ∀ x ∈ L, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=
  List.forall_mem_cons.2 ⟨a0,
  List.forall_mem_cons.2 ⟨a1,
  List.forall_mem_cons.2 ⟨a2,
  List.forall_mem_cons.2 ⟨a3,
  List.forall_mem_cons.2 ⟨a4,
  List.forall_mem_cons.2 ⟨a5,
  List.forall_mem_cons.2 ⟨a6,
  List.forall_mem_cons.2 ⟨a7,
  List.forall_mem_cons.2 ⟨a8,
  List.forall_mem_cons.2 ⟨a9,
  List.forall_mem_cons.2 ⟨a10,
  List.forall_mem_cons.2 ⟨a11,
  List.forall_mem_cons.2 ⟨a12,
  List.forall_mem_cons.2 ⟨a13,
  List.forall_mem_cons.2 ⟨a14,
  List.forall_mem_cons.2 ⟨a15,
  List.forall_mem_cons.2 ⟨a16,
  List.forall_mem_cons.2 ⟨a17,
  List.forall_mem_cons.2 ⟨a18,
  List.forall_mem_cons.2 ⟨a19,
  List.forall_mem_cons.2 ⟨a20,
  List.forall_mem_cons.2 ⟨a21,
  List.forall_mem_cons.2 ⟨a22,
  List.forall_mem_cons.2 ⟨a23,
  List.forall_mem_cons.2 ⟨a24,
  List.forall_mem_cons.2 ⟨a25,
  List.forall_mem_cons.2 ⟨a26,
  List.forall_mem_cons.2 ⟨a27,
  List.forall_mem_cons.2 ⟨a28,
  List.forall_mem_cons.2 ⟨a29,
  List.forall_mem_cons.2 ⟨a30,
  List.forall_mem_cons.2 ⟨a31,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end SquareCover.Layer.Side.Data.S26
