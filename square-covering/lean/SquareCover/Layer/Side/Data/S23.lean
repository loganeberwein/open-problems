import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S23

theorem a0 : check frOps (angleData 31051 1000000 883 45000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 62151 2000000 661 22500000) = true := by decide +kernel
theorem a2 : check frOps (angleData 155517 5000000 1189 45000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 62257 2000000 107 4500000) = true := by decide +kernel
theorem a4 : check frOps (angleData 311511 10000000 241 11250000) = true := by decide +kernel
theorem a5 : check frOps (angleData 155857 5000000 863 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 155977 5000000 1297 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 78057 2500000 1169 45000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 156237 5000000 209 9000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 62539 2000000 59 2812500) = true := by decide +kernel
theorem a10 : check frOps (angleData 156447 5000000 847 45000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 31313 1000000 1277 45000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 313399 10000000 143 5625000) = true := by decide +kernel
theorem a13 : check frOps (angleData 313641 10000000 517 22500000) = true := by decide +kernel
theorem a14 : check frOps (angleData 313859 10000000 29 1406250) = true := by decide +kernel
theorem a15 : check frOps (angleData 62811 2000000 209 11250000) = true := by decide +kernel
theorem a16 : check frOps (angleData 314287 10000000 313 11250000) = true := by decide +kernel
theorem a17 : check frOps (angleData 314551 10000000 281 11250000) = true := by decide +kernel
theorem a18 : check frOps (angleData 78697 2500000 1009 45000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 315001 10000000 227 11250000) = true := by decide +kernel
theorem a20 : check frOps (angleData 157627 5000000 1369 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 315543 10000000 77 2812500) = true := by decide +kernel
theorem a22 : check frOps (angleData 315803 10000000 277 11250000) = true := by decide +kernel
theorem a23 : check frOps (angleData 316037 10000000 499 22500000) = true := by decide +kernel
theorem a24 : check frOps (angleData 316247 10000000 223 11250000) = true := by decide +kernel
theorem a25 : check frOps (angleData 63299 2000000 67 2250000) = true := by decide +kernel
theorem a26 : check frOps (angleData 158389 5000000 1207 45000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 317033 10000000 17 703125) = true := by decide +kernel
theorem a28 : check frOps (angleData 158631 5000000 973 45000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 79367 2500000 881 45000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 19857 625000 263 9000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 31799 1000000 1187 45000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(31051, 1000000, 883, 45000000),
   (62151, 2000000, 661, 22500000),
   (155517, 5000000, 1189, 45000000),
   (62257, 2000000, 107, 4500000),
   (311511, 10000000, 241, 11250000),
   (155857, 5000000, 863, 45000000),
   (155977, 5000000, 1297, 45000000),
   (78057, 2500000, 1169, 45000000),
   (156237, 5000000, 209, 9000000),
   (62539, 2000000, 59, 2812500),
   (156447, 5000000, 847, 45000000),
   (31313, 1000000, 1277, 45000000),
   (313399, 10000000, 143, 5625000),
   (313641, 10000000, 517, 22500000),
   (313859, 10000000, 29, 1406250),
   (62811, 2000000, 209, 11250000),
   (314287, 10000000, 313, 11250000),
   (314551, 10000000, 281, 11250000),
   (78697, 2500000, 1009, 45000000),
   (315001, 10000000, 227, 11250000),
   (157627, 5000000, 1369, 45000000),
   (315543, 10000000, 77, 2812500),
   (315803, 10000000, 277, 11250000),
   (316037, 10000000, 499, 22500000),
   (316247, 10000000, 223, 11250000),
   (63299, 2000000, 67, 2250000),
   (158389, 5000000, 1207, 45000000),
   (317033, 10000000, 17, 703125),
   (158631, 5000000, 973, 45000000),
   (79367, 2500000, 881, 45000000),
   (19857, 625000, 263, 9000000),
   (31799, 1000000, 1187, 45000000)]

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

end SquareCover.Layer.Side.Data.S23
