import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S28

theorem a0 : check frOps (angleData 35277 1000000 1387 45000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 353063 10000000 1 36000) = true := by decide +kernel
theorem a2 : check frOps (angleData 353327 10000000 563 22500000) = true := by decide +kernel
theorem a3 : check frOps (angleData 8841 250000 1691 45000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 88499 2500000 1513 45000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 88579 2500000 1367 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 88651 2500000 49 1800000) = true := by decide +kernel
theorem a7 : check frOps (angleData 354863 10000000 553 22500000) = true := by decide +kernel
theorem a8 : check frOps (angleData 35517 1000000 1657 45000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 1111 31250 1493 45000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 71167 2000000 671 22500000) = true := by decide +kernel
theorem a11 : check frOps (angleData 178059 5000000 241 9000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 89093 2500000 1081 45000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 356673 10000000 407 11250000) = true := by decide +kernel
theorem a14 : check frOps (angleData 44627 1250000 1459 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 89331 2500000 1313 45000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 357601 10000000 59 2250000) = true := by decide +kernel
theorem a17 : check frOps (angleData 7157 200000 1061 45000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 179073 5000000 1603 45000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 89621 2500000 1439 45000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 89697 2500000 1297 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 359061 10000000 29 1125000) = true := by decide +kernel
theorem a22 : check frOps (angleData 44923 1250000 1747 45000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 359753 10000000 787 22500000) = true := by decide +kernel
theorem a24 : check frOps (angleData 72017 2000000 707 22500000) = true := by decide +kernel
theorem a25 : check frOps (angleData 360383 10000000 317 11250000) = true := by decide +kernel
theorem a26 : check frOps (angleData 360651 10000000 143 5625000) = true := by decide +kernel
theorem a27 : check frOps (angleData 360969 10000000 859 22500000) = true := by decide +kernel
theorem a28 : check frOps (angleData 361331 10000000 77 2250000) = true := by decide +kernel
theorem a29 : check frOps (angleData 45207 1250000 277 9000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 361949 10000000 313 11250000) = true := by decide +kernel
theorem a31 : check frOps (angleData 362213 10000000 281 11250000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(35277, 1000000, 1387, 45000000),
   (353063, 10000000, 1, 36000),
   (353327, 10000000, 563, 22500000),
   (8841, 250000, 1691, 45000000),
   (88499, 2500000, 1513, 45000000),
   (88579, 2500000, 1367, 45000000),
   (88651, 2500000, 49, 1800000),
   (354863, 10000000, 553, 22500000),
   (35517, 1000000, 1657, 45000000),
   (1111, 31250, 1493, 45000000),
   (71167, 2000000, 671, 22500000),
   (178059, 5000000, 241, 9000000),
   (89093, 2500000, 1081, 45000000),
   (356673, 10000000, 407, 11250000),
   (44627, 1250000, 1459, 45000000),
   (89331, 2500000, 1313, 45000000),
   (357601, 10000000, 59, 2250000),
   (7157, 200000, 1061, 45000000),
   (179073, 5000000, 1603, 45000000),
   (89621, 2500000, 1439, 45000000),
   (89697, 2500000, 1297, 45000000),
   (359061, 10000000, 29, 1125000),
   (44923, 1250000, 1747, 45000000),
   (359753, 10000000, 787, 22500000),
   (72017, 2000000, 707, 22500000),
   (360383, 10000000, 317, 11250000),
   (360651, 10000000, 143, 5625000),
   (360969, 10000000, 859, 22500000),
   (361331, 10000000, 77, 2250000),
   (45207, 1250000, 277, 9000000),
   (361949, 10000000, 313, 11250000),
   (362213, 10000000, 281, 11250000)]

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

end SquareCover.Layer.Side.Data.S28
