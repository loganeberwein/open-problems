import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S60

theorem a0 : check frOps (angleData 652781 2500000 7783 20000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 2615989 10000000 11677 20000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 524307 2000000 10507 20000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 1313263 5000000 9457 20000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 1315509 5000000 8511 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 2635061 10000000 7661 20000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 2639849 10000000 11491 20000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 2645307 10000000 10341 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 265177 1000000 15511 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 1329569 5000000 13961 20000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 2665769 10000000 12563 20000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 2673621 10000000 3769 4000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 2670931 10000000 35929 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 534311 2000000 53927 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 2672491 10000000 80857 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 334237 1250000 121463 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 669001 2500000 182089 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 1339583 5000000 273239 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 268391 1000000 409897 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 2691027 10000000 614951 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 2701703 10000000 922393 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1356937 5000000 830231 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 681207 2500000 149429 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 13689 50000 1120823 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 688147 2500000 1008649 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 2765897 10000000 907847 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 1390829 5000000 1361737 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 22397 80000 1225511 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 563159 2000000 1102969 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 22148 78125 1654487 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 1428387 5000000 1489033 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 2876421 10000000 268027 144000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(652781, 2500000, 7783, 20000000),
   (2615989, 10000000, 11677, 20000000),
   (524307, 2000000, 10507, 20000000),
   (1313263, 5000000, 9457, 20000000),
   (1315509, 5000000, 8511, 20000000),
   (2635061, 10000000, 7661, 20000000),
   (2639849, 10000000, 11491, 20000000),
   (2645307, 10000000, 10341, 20000000),
   (265177, 1000000, 15511, 20000000),
   (1329569, 5000000, 13961, 20000000),
   (2665769, 10000000, 12563, 20000000),
   (2673621, 10000000, 3769, 4000000),
   (2670931, 10000000, 35929, 720000000),
   (534311, 2000000, 53927, 720000000),
   (2672491, 10000000, 80857, 720000000),
   (334237, 1250000, 121463, 720000000),
   (669001, 2500000, 182089, 720000000),
   (1339583, 5000000, 273239, 720000000),
   (268391, 1000000, 409897, 720000000),
   (2691027, 10000000, 614951, 720000000),
   (2701703, 10000000, 922393, 720000000),
   (1356937, 5000000, 830231, 720000000),
   (681207, 2500000, 149429, 144000000),
   (13689, 50000, 1120823, 720000000),
   (688147, 2500000, 1008649, 720000000),
   (2765897, 10000000, 907847, 720000000),
   (1390829, 5000000, 1361737, 720000000),
   (22397, 80000, 1225511, 720000000),
   (563159, 2000000, 1102969, 720000000),
   (22148, 78125, 1654487, 720000000),
   (1428387, 5000000, 1489033, 720000000),
   (2876421, 10000000, 268027, 144000000)]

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

end SquareCover.Layer.Side.Data.S60
