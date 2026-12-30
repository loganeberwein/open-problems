import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S47

theorem a0 : check frOps (angleData 350349 5000000 389 2812500) = true := by decide +kernel
theorem a1 : check frOps (angleData 175503 2500000 2801 22500000) = true := by decide +kernel
theorem a2 : check frOps (angleData 351597 5000000 1259 11250000) = true := by decide +kernel
theorem a3 : check frOps (angleData 704257 10000000 4531 45000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 352607 5000000 2041 22500000) = true := by decide +kernel
theorem a5 : check frOps (angleData 176587 2500000 1531 11250000) = true := by decide +kernel
theorem a6 : check frOps (angleData 707641 10000000 5513 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 177201 2500000 2477 22500000) = true := by decide +kernel
theorem a8 : check frOps (angleData 14197 200000 223 2250000) = true := by decide +kernel
theorem a9 : check frOps (angleData 88849 1250000 2009 22500000) = true := by decide +kernel
theorem a10 : check frOps (angleData 177977 2500000 3013 22500000) = true := by decide +kernel
theorem a11 : check frOps (angleData 35659 500000 2711 22500000) = true := by decide +kernel
theorem a12 : check frOps (angleData 178581 2500000 2437 22500000) = true := by decide +kernel
theorem a13 : check frOps (angleData 715353 10000000 4387 45000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 716279 10000000 3947 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 11209 156250 2963 22500000) = true := by decide +kernel
theorem a16 : check frOps (angleData 718627 10000000 5333 45000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 719753 10000000 4801 45000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 360383 5000000 1079 11250000) = true := by decide +kernel
theorem a19 : check frOps (angleData 144393 2000000 259 1800000) = true := by decide +kernel
theorem a20 : check frOps (angleData 180833 2500000 1457 11250000) = true := by decide +kernel
theorem a21 : check frOps (angleData 362281 5000000 2621 22500000) = true := by decide +kernel
theorem a22 : check frOps (angleData 725669 10000000 4721 45000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 145333 2000000 4243 45000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 181961 2500000 199 1406250) = true := by decide +kernel
theorem a25 : check frOps (angleData 729189 10000000 5737 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 913 12500 2581 22500000) = true := by decide +kernel
theorem a27 : check frOps (angleData 731489 10000000 4639 45000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 732469 10000000 4181 45000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 73363 1000000 1567 11250000) = true := by decide +kernel
theorem a30 : check frOps (angleData 734953 10000000 5639 45000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 736143 10000000 5071 45000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(350349, 5000000, 389, 2812500),
   (175503, 2500000, 2801, 22500000),
   (351597, 5000000, 1259, 11250000),
   (704257, 10000000, 4531, 45000000),
   (352607, 5000000, 2041, 22500000),
   (176587, 2500000, 1531, 11250000),
   (707641, 10000000, 5513, 45000000),
   (177201, 2500000, 2477, 22500000),
   (14197, 200000, 223, 2250000),
   (88849, 1250000, 2009, 22500000),
   (177977, 2500000, 3013, 22500000),
   (35659, 500000, 2711, 22500000),
   (178581, 2500000, 2437, 22500000),
   (715353, 10000000, 4387, 45000000),
   (716279, 10000000, 3947, 45000000),
   (11209, 156250, 2963, 22500000),
   (718627, 10000000, 5333, 45000000),
   (719753, 10000000, 4801, 45000000),
   (360383, 5000000, 1079, 11250000),
   (144393, 2000000, 259, 1800000),
   (180833, 2500000, 1457, 11250000),
   (362281, 5000000, 2621, 22500000),
   (725669, 10000000, 4721, 45000000),
   (145333, 2000000, 4243, 45000000),
   (181961, 2500000, 199, 1406250),
   (729189, 10000000, 5737, 45000000),
   (913, 12500, 2581, 22500000),
   (731489, 10000000, 4639, 45000000),
   (732469, 10000000, 4181, 45000000),
   (73363, 1000000, 1567, 11250000),
   (734953, 10000000, 5639, 45000000),
   (736143, 10000000, 5071, 45000000)]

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

end SquareCover.Layer.Side.Data.S47
