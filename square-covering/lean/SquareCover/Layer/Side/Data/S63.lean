import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S63

theorem a0 : check frOps (angleData 3798501 10000000 244237 180000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 3811391 10000000 219803 180000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 238937 625000 197833 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 1910361 5000000 35953 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 1910673 5000000 53903 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 1911141 5000000 80881 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 3823687 10000000 121439 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 765159 2000000 182113 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 3828957 10000000 54643 144000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 3833701 10000000 409921 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 1920409 5000000 614927 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 1925747 5000000 922417 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 772733 2000000 830207 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 3874619 10000000 747169 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 3884477 10000000 672383 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 3896151 10000000 1008673 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 195473 500000 907823 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 1960719 5000000 817009 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 1966109 5000000 735311 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 493123 1250000 1102993 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 3959537 10000000 992639 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1986317 5000000 893329 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 3984421 10000000 803999 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 199919 500000 1206097 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 4014293 10000000 8683 5760000) = true := by decide +kernel
theorem a25 : check frOps (angleData 2014307 5000000 976849 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 4041503 10000000 879167 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 4053103 10000000 791233 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 4063543 10000000 712127 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 4072939 10000000 640897 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 816279 2000000 576767 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 817801 2000000 519073 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(3798501, 10000000, 244237, 180000000),
   (3811391, 10000000, 219803, 180000000),
   (238937, 625000, 197833, 180000000),
   (1910361, 5000000, 35953, 720000000),
   (1910673, 5000000, 53903, 720000000),
   (1911141, 5000000, 80881, 720000000),
   (3823687, 10000000, 121439, 720000000),
   (765159, 2000000, 182113, 720000000),
   (3828957, 10000000, 54643, 144000000),
   (3833701, 10000000, 409921, 720000000),
   (1920409, 5000000, 614927, 720000000),
   (1925747, 5000000, 922417, 720000000),
   (772733, 2000000, 830207, 720000000),
   (3874619, 10000000, 747169, 720000000),
   (3884477, 10000000, 672383, 720000000),
   (3896151, 10000000, 1008673, 720000000),
   (195473, 500000, 907823, 720000000),
   (1960719, 5000000, 817009, 720000000),
   (1966109, 5000000, 735311, 720000000),
   (493123, 1250000, 1102993, 720000000),
   (3959537, 10000000, 992639, 720000000),
   (1986317, 5000000, 893329, 720000000),
   (3984421, 10000000, 803999, 720000000),
   (199919, 500000, 1206097, 720000000),
   (4014293, 10000000, 8683, 5760000),
   (2014307, 5000000, 976849, 720000000),
   (4041503, 10000000, 879167, 720000000),
   (4053103, 10000000, 791233, 720000000),
   (4063543, 10000000, 712127, 720000000),
   (4072939, 10000000, 640897, 720000000),
   (816279, 2000000, 576767, 720000000),
   (817801, 2000000, 519073, 720000000)]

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

end SquareCover.Layer.Side.Data.S63
