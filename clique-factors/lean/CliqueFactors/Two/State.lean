import CliqueFactors.Two.Digraph

/-!
# Two deficient vertices, part 2: rooted colourings and recolouring

`Big F W m k r p c`: all classes have size `k`, except that `r` has one vertex less and `p` one
vertex more (for `p = r` this is an equitable colouring).
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W : Finset α} {c : α → ℕ} {m k r p : ℕ}

structure Big (F : SimpleGraph α) (W : Finset α) (m k r p : ℕ) (c : α → ℕ) : Prop where
  lt : ∀ v ∈ W, c v < m
  prop : Proper F W c
  rm : r < m
  pm : p < m
  card : ∀ i < m, (cls W c i).card + (if i = r then 1 else 0) = k + (if i = p then 1 else 0)

/-- the vertices whose colour is outside `J` -/
noncomputable def Bk (W : Finset α) (c : α → ℕ) (J : Finset ℕ) : Finset α := W.filter fun v => c v ∉ J

theorem mem_bk {J : Finset ℕ} {v : α} : v ∈ Bk W c J ↔ v ∈ W ∧ c v ∉ J := mem_filter

theorem arc_iff {i j : ℕ} :
    Arc F W c i j ↔ i ≠ j ∧ ∃ u ∈ cls W c i, ∀ w ∈ cls W c j, ¬ F.Adj u w := by
  unfold Arc Movable
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨u, hu, hc, h⟩
    exact ⟨u, mem_cls.2 ⟨hu, hc⟩, fun w hw => h w (mem_cls.1 hw).1 (mem_cls.1 hw).2⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, (mem_cls.1 hu).1, (mem_cls.1 hu).2, fun w hw hc => h w (mem_cls.2 ⟨hw, hc⟩)⟩

theorem Big.finish (h : Big F W m k r p c) (hr : ReflTransGen (Arc F W c) p r) :
    ∃ c, Equit F W m k c := by
  obtain ⟨s, hs⟩ := RA.of_reach hr
  have hsm : ∀ t ∈ s, t < m := by
    intro t ht
    rcases ReflTransGen.cases_head (hs.reach t ht) with e | ⟨j, hj, _⟩
    · rw [e]; exact h.rm
    · obtain ⟨_, u, hu, hc, _⟩ := hj
      rw [← hc]; exact h.lt u hu
  obtain ⟨c', h1, h2, h3, _⟩ := shift h.prop h.lt hs hsm
  refine ⟨c', h2, h1, fun i hi => ?_⟩
  have := h3 i
  have := h.card i hi
  omega

/-- colour with prescribed classes on `J` and the colouring `d` elsewhere -/
theorem rebuild {J : Finset ℕ} {q : ℕ} {Y : Finset α} {I : ℕ → Finset α} {d : α → ℕ}
    (hJ : J ⊆ range m) (hq : q + J.card = m)
    (hcov : ∀ v, (v ∈ Y ∨ ∃ j ∈ J, v ∈ I j) ↔ v ∈ W)
    (hdY : ∀ j ∈ J, ∀ v ∈ I j, v ∉ Y)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, ∀ v, v ∈ I i → v ∈ I j → i = j)
    (hind : ∀ j ∈ J, ∀ a ∈ I j, ∀ b ∈ I j, ¬ F.Adj a b)
    (hd : Proper F Y d) (hdq : ∀ v ∈ Y, d v < q) :
    ∃ (c' : α → ℕ) (e : ℕ → ℕ), (∀ n < q, e n < m ∧ e n ∉ J) ∧
      (∀ i < m, i ∉ J → ∃ n < q, e n = i) ∧ (∀ v ∈ W, c' v < m) ∧ Proper F W c' ∧
      (∀ v ∈ Y, c' v ∉ J) ∧ (∀ j ∈ J, cls W c' j = I j) ∧
      (∀ n < q, cls W c' (e n) = cls Y d n) := by
  let cA : α → ℕ := fun v => if h : ∃ j ∈ J, v ∈ I j then h.choose else 0
  have hcA : ∀ j ∈ J, ∀ v ∈ I j, cA v = j := by
    intro j hj v hv
    have h : ∃ j ∈ J, v ∈ I j := ⟨j, hj, hv⟩
    simp only [cA, dif_pos h]
    exact hdis _ h.choose_spec.1 j hj v h.choose_spec.2 hv
  have out : ∀ v ∈ W \ Y, ∃ j ∈ J, v ∈ I j := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    exact ((hcov v).2 h1).resolve_left h2
  obtain ⟨c', e, h1, h2, h3, h4, h5, h6, h7⟩ := glue (F := F) (W := W) (m := m) (q := q) (J := J)
    (Y := Y) (cA := cA) (d := d) (fun v hv => (hcov v).1 (Or.inl hv)) hJ hq
    (by
      intro a ha b hb hab heq
      obtain ⟨i, hi, hai⟩ := out a ha
      obtain ⟨j, hj, hbj⟩ := out b hb
      rw [hcA i hi a hai, hcA j hj b hbj] at heq
      exact hind i hi a hai b (heq ▸ hbj) hab)
    (by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := out v hv
      rw [hcA i hi v hvi]; exact hi) hd hdq
  refine ⟨c', e, h1, h2, h3, h4, fun v hv => ?_, fun j hj => ?_, h7⟩
  · rw [h5 v hv]; exact (h1 _ (hdq v hv)).2
  · rw [h6 j hj]
    ext v
    rw [mem_cls]
    constructor
    · rintro ⟨hv, hc⟩
      obtain ⟨i, hi, hvi⟩ := out v hv
      rw [hcA i hi v hvi] at hc
      exact hc ▸ hvi
    · intro hv
      exact ⟨mem_sdiff.2 ⟨(hcov v).1 (Or.inr ⟨j, hj, hv⟩), hdY j hj v hv⟩, hcA j hj v hv⟩

/-- the vertices outside the classes of `J`, coloured by `d` with one class `n0` too large -/
structure Over (F : SimpleGraph α) (Y : Finset α) (q k n0 : ℕ) (d : α → ℕ) : Prop where
  lt : ∀ v ∈ Y, d v < q
  prop : Proper F Y d
  hn : n0 < q
  card : ∀ n < q, (cls Y d n).card = k + (if n = n0 then 1 else 0)

theorem change_in {J : Finset ℕ} {q p' : ℕ} {Y : Finset α} {I : ℕ → Finset α} {d : α → ℕ}
    (hrm : r < m) (hr : r ∈ J)
    (hJ : J ⊆ range m) (hq : q + J.card = m)
    (hcov : ∀ v, (v ∈ Y ∨ ∃ j ∈ J, v ∈ I j) ↔ v ∈ W)
    (hdY : ∀ j ∈ J, ∀ v ∈ I j, v ∉ Y)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, ∀ v, v ∈ I i → v ∈ I j → i = j)
    (hind : ∀ j ∈ J, ∀ a ∈ I j, ∀ b ∈ I j, ¬ F.Adj a b)
    (hp' : p' ∈ J)
    (hsz : ∀ j ∈ J, (I j).card + (if j = r then 1 else 0) = k + (if j = p' then 1 else 0))
    (hd : Equit F Y q k d) :
    ∃ c', Big F W m k r p' c' ∧ (∀ j ∈ J, cls W c' j = I j) ∧ (∀ v ∈ Y, c' v ∉ J) := by
  obtain ⟨c', e, h1, h2, h3, h4, h5, h6, h7⟩ := rebuild hJ hq hcov hdY hdis hind hd.2.1 hd.1
  refine ⟨c', ⟨h3, h4, hrm, mem_range.1 (hJ hp'), fun i hi => ?_⟩, h6, h5⟩
  by_cases hiJ : i ∈ J
  · rw [h6 i hiJ]; exact hsz i hiJ
  · obtain ⟨n, hn, rfl⟩ := h2 i hi hiJ
    rw [h7 n hn, hd.2.2 n hn, if_neg (fun h : e n = r => hiJ (h ▸ hr)),
      if_neg (fun h : e n = p' => hiJ (h ▸ hp'))]

theorem change_out {J : Finset ℕ} {q n0 : ℕ} {Y : Finset α} {I : ℕ → Finset α} {d : α → ℕ}
    (hrm : r < m) (hr : r ∈ J)
    (hJ : J ⊆ range m) (hq : q + J.card = m)
    (hcov : ∀ v, (v ∈ Y ∨ ∃ j ∈ J, v ∈ I j) ↔ v ∈ W)
    (hdY : ∀ j ∈ J, ∀ v ∈ I j, v ∉ Y)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, ∀ v, v ∈ I i → v ∈ I j → i = j)
    (hind : ∀ j ∈ J, ∀ a ∈ I j, ∀ b ∈ I j, ¬ F.Adj a b)
    (hsz : ∀ j ∈ J, (I j).card + (if j = r then 1 else 0) = k)
    (hd : Over F Y q k n0 d) :
    ∃ c' p', p' ∉ J ∧ Big F W m k r p' c' ∧ (∀ j ∈ J, cls W c' j = I j) ∧
      (∀ v ∈ Y, c' v ∉ J) ∧ ∀ v ∈ Y, d v = n0 → c' v = p' := by
  obtain ⟨c', e, h1, h2, h3, h4, h5, h6, h7⟩ := rebuild hJ hq hcov hdY hdis hind hd.prop hd.lt
  have h0 := h1 n0 hd.hn
  refine ⟨c', e n0, h0.2, ⟨h3, h4, hrm, h0.1, fun i hi => ?_⟩, h6, h5, fun v hv hvn =>
    (mem_cls.1 ((Finset.ext_iff.1 (h7 n0 hd.hn) v).2 (mem_cls.2 ⟨hv, hvn⟩))).2⟩
  by_cases hiJ : i ∈ J
  · rw [h6 i hiJ, if_neg (fun h : i = e n0 => h0.2 (h ▸ hiJ))]; exact hsz i hiJ
  · obtain ⟨n, hn, rfl⟩ := h2 i hi hiJ
    rw [if_neg (fun h : e n = r => hiJ (h ▸ hr)), h7 n hn, hd.card n hn]
    by_cases hnn : n = n0
    · rw [if_pos hnn, if_pos (by rw [hnn])]
    · rw [if_neg hnn, if_neg (fun e' => ?_)]
      have hne : (cls Y d n0).Nonempty := card_pos.1 (by rw [hd.card n0 hd.hn]; simp)
      obtain ⟨v, hv⟩ := hne
      have hv' := hv
      rw [← h7 n0 hd.hn, ← e', h7 n hn] at hv'
      exact hnn ((mem_cls.1 hv').2.symm.trans (mem_cls.1 hv).2)

/-- put one more vertex into a free class -/
theorem insert_free {Y : Finset α} {q : ℕ} {d : α → ℕ} {z : α} (hd : Equit F Y q k d) (hz : z ∉ Y)
    (hdeg : deg F Y z < q) : ∃ d' n0, Over F (insert z Y) q k n0 d' := by
  obtain ⟨n, hn, hnz⟩ : ∃ n < q, ∀ w ∈ Y, d w = n → ¬ F.Adj z w := by
    have : ((Y.filter (F.Adj z)).image d).card < (range q).card := by
      rw [card_range]; exact lt_of_le_of_lt card_image_le hdeg
    obtain ⟨n, hn, hnn⟩ := exists_mem_notMem_of_card_lt_card this
    exact ⟨n, mem_range.1 hn, fun w hw hdw hadj =>
      hnn (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hadj⟩, hdw⟩)⟩
  have dz : Function.update d z n z = n := Function.update_self _ _ _
  have dn : ∀ v ∈ Y, Function.update d z n v = d v := fun v hv =>
    Function.update_of_ne (fun e : v = z => hz (e ▸ hv)) _ _
  refine ⟨Function.update d z n, n, ?_, ?_, hn, ?_⟩
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · rw [dz]; exact hn
    · rw [dn v hv]; exact hd.1 v hv
  · intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab.ne
    · rw [ha', dz, dn b hb']; exact fun e => hnz b hb' e.symm (ha' ▸ hab)
    · rw [hb', dz, dn a ha']; exact fun e => hnz a ha' e (hb' ▸ hab.symm)
    · rw [dn a ha', dn b hb']; exact hd.2.1 a ha' b hb' hab
  · intro i hi
    have h1 : cls Y (Function.update d z n) i = cls Y d i := by
      ext v
      rw [mem_cls, mem_cls]
      exact and_congr_right fun hv => by rw [dn v hv]
    unfold cls
    rw [filter_insert, dz]
    by_cases h : i = n
    · rw [if_pos h.symm, if_pos h, card_insert_of_notMem (fun h => hz (mem_filter.1 h).1)]
      exact congrArg (· + 1) ((congrArg card h1).trans (hd.2.2 i hi))
    · rw [if_neg (Ne.symm h), if_neg h, add_zero]
      exact (congrArg card h1).trans (hd.2.2 i hi)

/-! ### Accessible classes -/

theorem acc_conn (hrm : r < m) (hlt : ∀ v ∈ W, c v < m) : Conn (Arc F W c) r (Acc F W c m r) := by
  have mem : ∀ i, i ∈ Acc F W c m r ↔ i < m ∧ ReflTransGen (Arc F W c) i r := fun i => by
    rw [Acc, mem_filter, mem_range]
  refine ⟨(mem r).2 ⟨hrm, .refl⟩, fun x hx => ?_⟩
  have h := ((mem x).1 hx).2
  clear hx
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hb ih =>
    obtain ⟨_, u, hu, hc, _⟩ := id hab
    refine ih.head ⟨hab, (mem a).2 ⟨hc ▸ hlt u hu, hb.head hab⟩, (mem b).2 ⟨?_, hb⟩⟩
    rcases ReflTransGen.cases_head hb with e | ⟨j, ⟨_, u, hu, hc, _⟩, _⟩
    · rw [e]; exact hrm
    · exact hc ▸ hlt u hu

theorem conn_subset_acc {P : Finset ℕ} (hP : P ⊆ range m) (h : Conn (Arc F W c) r P) :
    P ⊆ Acc F W c m r := fun x hx =>
  mem_filter.2 ⟨hP hx, rtg_mono (fun _ _ h => h.1) (h.2 x hx)⟩

theorem acc_subset : Acc F W c m r ⊆ range m := filter_subset _ _

theorem acc_closed (hlt : ∀ v ∈ W, c v < m) {i j : ℕ} (hj : j ∈ Acc F W c m r)
    (h : Arc F W c i j) : i ∈ Acc F W c m r := by
  obtain ⟨_, u, hu, hc, _⟩ := id h
  exact mem_filter.2 ⟨mem_range.2 (hc ▸ hlt u hu), (mem_filter.1 hj).2.head h⟩

/-- arcs only depend on the classes -/
theorem arc_of_cls {c' : α → ℕ} {i j : ℕ} (hi : cls W c i ⊆ cls W c' i)
    (hj : cls W c' j ⊆ cls W c j) (h : Arc F W c i j) : Arc F W c' i j := by
  rw [arc_iff] at h ⊢
  obtain ⟨h1, u, hu, h2⟩ := h
  exact ⟨h1, u, hi hu, fun w hw => h2 w (hj hw)⟩

theorem Conn.congr_cls {c' : α → ℕ} {P : Finset ℕ} (h : Conn (Arc F W c) r P)
    (hc : ∀ j ∈ P, cls W c' j = cls W c j) : Conn (Arc F W c') r P :=
  h.congr fun a ha b hb hab => arc_of_cls (hc a ha).ge (hc b hb).le hab

/-- a path to the root survives when its first class grows -/
theorem reach_grow {c' : α → ℕ} {P : Finset ℕ} {X : ℕ} (h : Conn (Arc F W c) r P) (hX : X ∈ P)
    (hc : ∀ j ∈ P, j ≠ X → cls W c' j = cls W c j) (hcX : cls W c X ⊆ cls W c' X) :
    ReflTransGen (Arc F W c') X r := by
  obtain ⟨s, hs⟩ := RA.of_reach (h.2 X hX)
  have : RA (Arc F W c') r s X := hs.congr fun a _ b _ hbX hab => by
    refine arc_of_cls ?_ (hc b hab.2.2 hbX).le hab.1
    by_cases haX : a = X
    · rw [haX]; exact hcX
    · exact (hc a hab.2.1 haX).ge
  exact this.reach X this.start_mem

end CliqueFactors
