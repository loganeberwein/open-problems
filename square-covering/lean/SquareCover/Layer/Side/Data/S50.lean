import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S50

theorem a0 : check frOps (angleData 819113 10000000 10471 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 205089 2500000 9417 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 205457 2500000 2827 16000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 823507 10000000 12729 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 412509 5000000 11447 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 826377 10000000 10297 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 2069 25000 9271 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 829049 10000000 13913 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 830701 10000000 12519 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 832187 10000000 11257 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 208381 2500000 2027 16000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 104341 1250000 9129 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 418077 5000000 13687 80000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 837779 10000000 12313 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 839241 10000000 11079 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 840557 10000000 9977 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 210529 2500000 14967 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 843893 10000000 2693 16000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 211373 2500000 12119 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 846931 10000000 2181 16000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 424113 5000000 1963 16000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 849759 10000000 14713 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 425753 5000000 13239 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 426539 5000000 11913 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 854493 10000000 10727 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 855767 10000000 9657 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 214319 2500000 14487 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 214749 2500000 13033 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 860543 10000000 11719 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 172387 2000000 10553 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 26987 312500 15831 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 108183 1250000 14249 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(819113, 10000000, 10471, 80000000),
   (205089, 2500000, 9417, 80000000),
   (205457, 2500000, 2827, 16000000),
   (823507, 10000000, 12729, 80000000),
   (412509, 5000000, 11447, 80000000),
   (826377, 10000000, 10297, 80000000),
   (2069, 25000, 9271, 80000000),
   (829049, 10000000, 13913, 80000000),
   (830701, 10000000, 12519, 80000000),
   (832187, 10000000, 11257, 80000000),
   (208381, 2500000, 2027, 16000000),
   (104341, 1250000, 9129, 80000000),
   (418077, 5000000, 13687, 80000000),
   (837779, 10000000, 12313, 80000000),
   (839241, 10000000, 11079, 80000000),
   (840557, 10000000, 9977, 80000000),
   (210529, 2500000, 14967, 80000000),
   (843893, 10000000, 2693, 16000000),
   (211373, 2500000, 12119, 80000000),
   (846931, 10000000, 2181, 16000000),
   (424113, 5000000, 1963, 16000000),
   (849759, 10000000, 14713, 80000000),
   (425753, 5000000, 13239, 80000000),
   (426539, 5000000, 11913, 80000000),
   (854493, 10000000, 10727, 80000000),
   (855767, 10000000, 9657, 80000000),
   (214319, 2500000, 14487, 80000000),
   (214749, 2500000, 13033, 80000000),
   (860543, 10000000, 11719, 80000000),
   (172387, 2000000, 10553, 80000000),
   (26987, 312500, 15831, 80000000),
   (108183, 1250000, 14249, 80000000)]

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

end SquareCover.Layer.Side.Data.S50
