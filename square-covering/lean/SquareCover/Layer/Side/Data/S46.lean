import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S46

theorem a0 : check frOps (angleData 16689 250000 509 4500000) = true := by decide +kernel
theorem a1 : check frOps (angleData 334317 5000000 143 1406250) = true := by decide +kernel
theorem a2 : check frOps (angleData 837 12500 2059 22500000) = true := by decide +kernel
theorem a3 : check frOps (angleData 67047 1000000 58 703125) = true := by decide +kernel
theorem a4 : check frOps (angleData 671501 10000000 5567 45000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 168169 2500000 313 2812500) = true := by decide +kernel
theorem a6 : check frOps (angleData 673733 10000000 901 9000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 168671 2500000 2027 22500000) = true := by decide +kernel
theorem a8 : check frOps (angleData 33777 500000 73 900000) = true := by decide +kernel
theorem a9 : check frOps (angleData 338277 5000000 1369 11250000) = true := by decide +kernel
theorem a10 : check frOps (angleData 67771 1000000 77 703125) = true := by decide +kernel
theorem a11 : check frOps (angleData 543 8000 277 2812500) = true := by decide +kernel
theorem a12 : check frOps (angleData 135937 2000000 3983 45000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 340263 5000000 1793 22500000) = true := by decide +kernel
theorem a14 : check frOps (angleData 681523 10000000 5387 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 34133 500000 2423 22500000) = true := by decide +kernel
theorem a16 : check frOps (angleData 683683 10000000 4361 45000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 684603 10000000 3919 45000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 171423 2500000 2941 22500000) = true := by decide +kernel
theorem a19 : check frOps (angleData 343467 5000000 331 2812500) = true := by decide +kernel
theorem a20 : check frOps (angleData 172013 2500000 2383 22500000) = true := by decide +kernel
theorem a21 : check frOps (angleData 344529 5000000 67 703125) = true := by decide +kernel
theorem a22 : check frOps (angleData 689963 10000000 3857 45000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 138207 2000000 5791 45000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 692257 10000000 5207 45000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 173339 2500000 1171 11250000) = true := by decide +kernel
theorem a26 : check frOps (angleData 138869 2000000 4217 45000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 139047 2000000 3793 45000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 696289 10000000 5693 45000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 697491 10000000 41 360000) = true := by decide +kernel
theorem a30 : check frOps (angleData 698573 10000000 4613 45000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 349773 5000000 259 2812500) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(16689, 250000, 509, 4500000),
   (334317, 5000000, 143, 1406250),
   (837, 12500, 2059, 22500000),
   (67047, 1000000, 58, 703125),
   (671501, 10000000, 5567, 45000000),
   (168169, 2500000, 313, 2812500),
   (673733, 10000000, 901, 9000000),
   (168671, 2500000, 2027, 22500000),
   (33777, 500000, 73, 900000),
   (338277, 5000000, 1369, 11250000),
   (67771, 1000000, 77, 703125),
   (543, 8000, 277, 2812500),
   (135937, 2000000, 3983, 45000000),
   (340263, 5000000, 1793, 22500000),
   (681523, 10000000, 5387, 45000000),
   (34133, 500000, 2423, 22500000),
   (683683, 10000000, 4361, 45000000),
   (684603, 10000000, 3919, 45000000),
   (171423, 2500000, 2941, 22500000),
   (343467, 5000000, 331, 2812500),
   (172013, 2500000, 2383, 22500000),
   (344529, 5000000, 67, 703125),
   (689963, 10000000, 3857, 45000000),
   (138207, 2000000, 5791, 45000000),
   (692257, 10000000, 5207, 45000000),
   (173339, 2500000, 1171, 11250000),
   (138869, 2000000, 4217, 45000000),
   (139047, 2000000, 3793, 45000000),
   (696289, 10000000, 5693, 45000000),
   (697491, 10000000, 41, 360000),
   (698573, 10000000, 4613, 45000000),
   (349773, 5000000, 259, 2812500)]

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

end SquareCover.Layer.Side.Data.S46
