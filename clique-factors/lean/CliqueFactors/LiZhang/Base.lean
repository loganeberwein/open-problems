import CliqueFactors.Target8

/-!
# The Li–Zhang theorem, undirected form: near-perfect triangle tilings

A tiling is a map `f : V → Option ι`; the class of `none` is the uncovered set and the classes of
`some q` are the triangles.  An exchange is a transposition.
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

noncomputable def cl (f : V → Option ι) (c : Option ι) : Finset V := univ.filter fun v => f v = c

theorem mem_cl {f : V → Option ι} {c : Option ι} {v : V} : v ∈ cl f c ↔ f v = c := by simp [cl]

/-- `S` is a clique of `G` -/
def IsC (G : SimpleGraph V) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b

def Valid (G : SimpleGraph V) (f : V → Option ι) : Prop :=
  (∀ c, (cl f c).card = 3) ∧ ∀ q, IsC G (cl f (some q))

variable {G : SimpleGraph V}

theorem isC_insert {a : V} {S : Finset V} (hS : IsC G S) (h : ∀ b ∈ S, a ≠ b → G.Adj a b) :
    IsC G (insert a S) := by
  intro x hx y hy hxy
  rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
  · exact absurd (hx'.trans hy'.symm) hxy
  · rw [hx'] at hxy ⊢; exact h y hy' hxy
  · rw [hy'] at hxy ⊢; exact (h x hx' hxy.symm).symm
  · exact hS x hx' y hy' hxy

theorem isC_triple {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) :
    IsC G {a, b, c} := by
  refine isC_insert (isC_insert (fun x hx y hy h => ?_) fun x hx _ => ?_) fun x hx _ => ?_
  · rw [mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) h
  · rw [mem_singleton.1 hx]; exact h3
  · rcases mem_insert.1 hx with h | h
    · rw [h]; exact h1
    · rw [mem_singleton.1 h]; exact h2

theorem card_triple {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]

/-- a partition into triangles indexed by `Option ι` is a triangle factor -/
theorem factor_of (g : V → Option ι) (h3 : ∀ c, (cl g c).card = 3) (hc : ∀ c, IsC G (cl g c)) :
    HasCliqueFactor G 3 := by
  refine ⟨univ.image (cl g), fun s hs => ?_, fun s hs t ht hst => ?_, ?_⟩
  · obtain ⟨c, _, rfl⟩ := mem_image.1 hs
    exact ⟨fun a ha b hb h => hc c a ha b hb h, h3 c⟩
  · obtain ⟨c, _, rfl⟩ := mem_image.1 (mem_coe.1 hs)
    obtain ⟨c', _, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    refine disjoint_left.2 fun v hv hv' => hst ?_
    change v ∈ cl g c at hv
    change v ∈ cl g c' at hv'
    rw [mem_cl] at hv hv'
    rw [← hv, ← hv']
  · ext v
    simp only [mem_univ, iff_true, mem_biUnion]
    exact ⟨cl g (g v), mem_image_of_mem _ (mem_univ _), mem_cl.2 rfl⟩

/-- if the uncovered vertices and one triangle can be covered by two disjoint triangles,
there is a triangle factor -/
theorem factor_two {f : V → Option ι} (hf : Valid G f) (q : ι) (T1 T2 : Finset V)
    (h1 : IsC G T1) (h2 : IsC G T2) (c1 : T1.card = 3) (c2 : T2.card = 3)
    (hd : Disjoint T1 T2) (hu : T1 ∪ T2 = cl f none ∪ cl f (some q)) : HasCliqueFactor G 3 := by
  set g : V → Option ι := fun v => if v ∈ T1 then none else if v ∈ T2 then some q else f v with hg
  have key : ∀ v, (v ∈ T1 ∨ v ∈ T2) ↔ (f v = none ∨ f v = some q) := fun v => by
    rw [← mem_union, hu, mem_union, mem_cl, mem_cl]
  have e1 : cl g none = T1 := by
    ext v
    rw [mem_cl]
    by_cases a : v ∈ T1
    · simp [hg, a]
    by_cases b : v ∈ T2
    · simp [hg, a, b]
    have := (not_congr (key v)).1 (by tauto)
    simp only [hg, a, b, if_false, iff_false]
    tauto
  have e2 : cl g (some q) = T2 := by
    ext v
    rw [mem_cl]
    by_cases a : v ∈ T1
    · have : v ∉ T2 := disjoint_left.1 hd a
      simp [hg, a, this]
    by_cases b : v ∈ T2
    · simp [hg, a, b]
    have := (not_congr (key v)).1 (by tauto)
    simp only [hg, a, b, if_false, iff_false]
    tauto
  have e3 : ∀ q', q' ≠ q → cl g (some q') = cl f (some q') := by
    intro q' hq
    ext v
    rw [mem_cl, mem_cl]
    by_cases a : v ∈ T1
    · have := (key v).1 (Or.inl a)
      have n : f v ≠ some q' := by
        rcases this with h | h <;> rw [h] <;> simp [Ne.symm hq]
      simp [hg, a, n]
    by_cases b : v ∈ T2
    · have := (key v).1 (Or.inr b)
      have n : f v ≠ some q' := by
        rcases this with h | h <;> rw [h] <;> simp [Ne.symm hq]
      simp [hg, a, b, n, Ne.symm hq]
    simp [hg, a, b]
  refine factor_of g (fun c => ?_) fun c => ?_
  · match c with
    | none => rw [e1]; exact c1
    | some q' =>
      by_cases h : q' = q
      · rw [h, e2]; exact c2
      · rw [e3 q' h]; exact hf.1 _
  · match c with
    | none => rw [e1]; exact h1
    | some q' =>
      by_cases h : q' = q
      · rw [h, e2]; exact h2
      · rw [e3 q' h]; exact hf.2 _

/-! ## Degrees into classes -/

theorem deg_sum (f : V → Option ι) (v : V) :
    deg G univ v = deg G (cl f none) v + ∑ q, deg G (cl f (some q)) v := by
  have h := card_eq_sum_card_fiberwise (s := univ.filter (G.Adj v)) (t := univ) (f := f)
    fun _ _ => mem_univ _
  rw [Fintype.sum_option] at h
  have e : ∀ c, ((univ.filter (G.Adj v)).filter fun u => f u = c) = (cl f c).filter (G.Adj v) := by
    intro c
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_cl, and_comm]
  simp only [e] at h
  exact h

theorem deg_le3 {f : V → Option ι} (hf : Valid G f) (c : Option ι) (v : V) :
    deg G (cl f c) v ≤ 3 :=
  (card_filter_le _ _).trans (hf.1 c).le

theorem adj_of_deg3 {f : V → Option ι} (hf : Valid G f) {c : Option ι} {v : V}
    (h : 3 ≤ deg G (cl f c) v) : ∀ u ∈ cl f c, G.Adj v u := by
  have : (cl f c).filter (G.Adj v) = cl f c :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hf.1 c]; exact h)
  intro u hu
  rw [← this] at hu
  exact (mem_filter.1 hu).2

theorem deg_pos {S : Finset V} {v u : V} (hu : u ∈ S) (h : G.Adj v u) : 0 < deg G S v :=
  card_pos.2 ⟨u, mem_filter.2 ⟨hu, h⟩⟩

theorem exists_of_deg {S : Finset V} {v : V} (h : 0 < deg G S v) : ∃ u ∈ S, G.Adj v u := by
  obtain ⟨u, hu⟩ := card_pos.1 h
  exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩

theorem deg_eq_zero {S : Finset V} {v : V} : deg G S v = 0 ↔ ∀ u ∈ S, ¬ G.Adj v u := by
  unfold deg
  rw [card_eq_zero, filter_eq_empty_iff]

theorem deg_full {S : Finset V} {v : V} (h : ∀ u ∈ S, G.Adj v u) : deg G S v = S.card := by
  unfold deg
  rw [filter_true_of_mem h]

/-- degree into three listed vertices -/
theorem deg_three {a b c v : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    deg G {a, b, c} v = (if G.Adj v a then 1 else 0) + (if G.Adj v b then 1 else 0)
      + (if G.Adj v c then 1 else 0) := by
  unfold deg
  rw [card_filter, sum_insert (by simp [h1, h2]), sum_pair h3, add_assoc]

/-! ## Exchanges -/

noncomputable def sw (f : V → Option ι) (x y : V) : V → Option ι := f ∘ Equiv.swap x y

theorem mem_cl_sw {f : V → Option ι} {x y v : V} {c : Option ι} :
    v ∈ cl (sw f x y) c ↔ Equiv.swap x y v ∈ cl f c := by
  rw [mem_cl, mem_cl]; rfl

theorem card_cl_sw (f : V → Option ι) (x y : V) (c : Option ι) :
    (cl (sw f x y) c).card = (cl f c).card :=
  card_equiv (Equiv.swap x y) fun _ => mem_cl_sw

variable {f : V → Option ι} {x y : V} {q : ι}

theorem sw_none (hx : f x = none) (hy : f y = some q) :
    cl (sw f x y) none = insert y ((cl f none).erase x) := by
  have hxy : x ≠ y := fun h => by rw [h, hy] at hx; exact absurd hx (by simp)
  ext v
  rw [mem_cl_sw, mem_insert, mem_erase, mem_cl, mem_cl]
  by_cases h1 : v = x
  · rw [h1, Equiv.swap_apply_left, hy]; simp [hxy]
  by_cases h2 : v = y
  · rw [h2, Equiv.swap_apply_right, hx]; simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

theorem sw_some (hx : f x = none) (hy : f y = some q) :
    cl (sw f x y) (some q) = insert x ((cl f (some q)).erase y) := by
  have hxy : x ≠ y := fun h => by rw [h, hy] at hx; exact absurd hx (by simp)
  ext v
  rw [mem_cl_sw, mem_insert, mem_erase, mem_cl, mem_cl]
  by_cases h1 : v = x
  · rw [h1, Equiv.swap_apply_left, hy]; simp
  by_cases h2 : v = y
  · rw [h2, Equiv.swap_apply_right, hx]; simp [hxy.symm]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

theorem sw_other (hx : f x = none) (hy : f y = some q) (q' : ι) (h : q' ≠ q) :
    cl (sw f x y) (some q') = cl f (some q') := by
  ext v
  rw [mem_cl_sw, mem_cl, mem_cl]
  by_cases h1 : v = x
  · rw [h1, Equiv.swap_apply_left, hy, hx]; simp [Ne.symm h]
  by_cases h2 : v = y
  · rw [h2, Equiv.swap_apply_right, hx, hy]; simp [Ne.symm h]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem sw_valid (hf : Valid G f) (hx : f x = none) (hy : f y = some q)
    (h : ∀ z ∈ cl f (some q), z ≠ y → G.Adj x z) : Valid G (sw f x y) := by
  refine ⟨fun c => (card_cl_sw f x y c).trans (hf.1 c), fun q' => ?_⟩
  by_cases hq : q' = q
  · rw [hq, sw_some hx hy]
    refine isC_insert (fun a ha b hb hab => ?_) fun b hb _ => ?_
    · exact hf.2 q a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
    · exact h b (mem_of_mem_erase hb) (mem_erase.1 hb).1
  · rw [sw_other hx hy q' hq]; exact hf.2 _

end LiZhang
end CliqueFactors
