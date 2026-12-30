import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S38

theorem a0 : check frOps (angleData 480527 10000000 973 20000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 480989 10000000 7 160000) = true := by decide +kernel
theorem a2 : check frOps (angleData 3762 78125 1313 20000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 6027 125000 1183 20000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 482721 10000000 1061 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 19329 400000 191 4000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 483679 10000000 861 20000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 484217 10000000 1291 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 48483 1000000 1161 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 485381 10000000 1043 20000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 485877 10000000 941 20000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 97293 2000000 1411 20000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 97427 2000000 1269 20000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 243869 5000000 1143 20000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 488281 10000000 1029 20000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 488769 10000000 923 20000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 489347 10000000 1389 20000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 245003 5000000 1247 20000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 490599 10000000 9 160000) = true := by decide +kernel
theorem a19 : check frOps (angleData 491133 10000000 1011 20000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 491613 10000000 909 20000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 492181 10000000 1363 20000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 492829 10000000 1229 20000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 123353 2500000 1103 20000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 30871 625000 993 20000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 61801 1250000 179 4000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 494967 10000000 1341 20000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 123901 2500000 1207 20000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 496177 10000000 217 4000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 124173 2500000 39 800000) = true := by decide +kernel
theorem a30 : check frOps (angleData 248651 5000000 293 4000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 248999 5000000 1319 20000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(480527, 10000000, 973, 20000000),
   (480989, 10000000, 7, 160000),
   (3762, 78125, 1313, 20000000),
   (6027, 125000, 1183, 20000000),
   (482721, 10000000, 1061, 20000000),
   (19329, 400000, 191, 4000000),
   (483679, 10000000, 861, 20000000),
   (484217, 10000000, 1291, 20000000),
   (48483, 1000000, 1161, 20000000),
   (485381, 10000000, 1043, 20000000),
   (485877, 10000000, 941, 20000000),
   (97293, 2000000, 1411, 20000000),
   (97427, 2000000, 1269, 20000000),
   (243869, 5000000, 1143, 20000000),
   (488281, 10000000, 1029, 20000000),
   (488769, 10000000, 923, 20000000),
   (489347, 10000000, 1389, 20000000),
   (245003, 5000000, 1247, 20000000),
   (490599, 10000000, 9, 160000),
   (491133, 10000000, 1011, 20000000),
   (491613, 10000000, 909, 20000000),
   (492181, 10000000, 1363, 20000000),
   (492829, 10000000, 1229, 20000000),
   (123353, 2500000, 1103, 20000000),
   (30871, 625000, 993, 20000000),
   (61801, 1250000, 179, 4000000),
   (494967, 10000000, 1341, 20000000),
   (123901, 2500000, 1207, 20000000),
   (496177, 10000000, 217, 4000000),
   (124173, 2500000, 39, 800000),
   (248651, 5000000, 293, 4000000),
   (248999, 5000000, 1319, 20000000)]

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

end SquareCover.Layer.Side.Data.S38
