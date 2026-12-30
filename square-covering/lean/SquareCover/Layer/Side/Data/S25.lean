import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S25

theorem a0 : check frOps (angleData 163109 5000000 1297 45000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 326491 10000000 29 1125000) = true := by decide +kernel
theorem a2 : check frOps (angleData 20421 625000 209 9000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 326957 10000000 59 2812500) = true := by decide +kernel
theorem a4 : check frOps (angleData 327219 10000000 707 22500000) = true := by decide +kernel
theorem a5 : check frOps (angleData 327517 10000000 317 11250000) = true := by decide +kernel
theorem a6 : check frOps (angleData 65557 2000000 143 5625000) = true := by decide +kernel
theorem a7 : check frOps (angleData 164013 5000000 41 1800000) = true := by decide +kernel
theorem a8 : check frOps (angleData 328243 10000000 29 1406250) = true := by decide +kernel
theorem a9 : check frOps (angleData 657 20000 277 9000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 328793 10000000 313 11250000) = true := by decide +kernel
theorem a11 : check frOps (angleData 329057 10000000 281 11250000) = true := by decide +kernel
theorem a12 : check frOps (angleData 164647 5000000 1009 45000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 329507 10000000 227 11250000) = true := by decide +kernel
theorem a14 : check frOps (angleData 329759 10000000 17 562500) = true := by decide +kernel
theorem a15 : check frOps (angleData 165023 5000000 1223 45000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 5161 156250 1099 45000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 41317 1250000 989 45000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 330811 10000000 743 22500000) = true := by decide +kernel
theorem a19 : check frOps (angleData 2649 80000 67 2250000) = true := by decide +kernel
theorem a20 : check frOps (angleData 20713 625000 1207 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 331663 10000000 17 703125) = true := by decide +kernel
theorem a22 : check frOps (angleData 82973 2500000 973 45000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 332163 10000000 733 22500000) = true := by decide +kernel
theorem a24 : check frOps (angleData 41559 1250000 263 9000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 1331 40000 1187 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 333 10000 1063 45000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 13329 400000 481 22500000) = true := by decide +kernel
theorem a28 : check frOps (angleData 83373 2500000 1441 45000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 83449 2500000 259 9000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 334069 10000000 581 22500000) = true := by decide +kernel
theorem a31 : check frOps (angleData 167157 5000000 1043 45000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(163109, 5000000, 1297, 45000000),
   (326491, 10000000, 29, 1125000),
   (20421, 625000, 209, 9000000),
   (326957, 10000000, 59, 2812500),
   (327219, 10000000, 707, 22500000),
   (327517, 10000000, 317, 11250000),
   (65557, 2000000, 143, 5625000),
   (164013, 5000000, 41, 1800000),
   (328243, 10000000, 29, 1406250),
   (657, 20000, 277, 9000000),
   (328793, 10000000, 313, 11250000),
   (329057, 10000000, 281, 11250000),
   (164647, 5000000, 1009, 45000000),
   (329507, 10000000, 227, 11250000),
   (329759, 10000000, 17, 562500),
   (165023, 5000000, 1223, 45000000),
   (5161, 156250, 1099, 45000000),
   (41317, 1250000, 989, 45000000),
   (330811, 10000000, 743, 22500000),
   (2649, 80000, 67, 2250000),
   (20713, 625000, 1207, 45000000),
   (331663, 10000000, 17, 703125),
   (82973, 2500000, 973, 45000000),
   (332163, 10000000, 733, 22500000),
   (41559, 1250000, 263, 9000000),
   (1331, 40000, 1187, 45000000),
   (333, 10000, 1063, 45000000),
   (13329, 400000, 481, 22500000),
   (83373, 2500000, 1441, 45000000),
   (83449, 2500000, 259, 9000000),
   (334069, 10000000, 581, 22500000),
   (167157, 5000000, 1043, 45000000)]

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

end SquareCover.Layer.Side.Data.S25
