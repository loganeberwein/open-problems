import CliqueFactors.Defs

/-!
# Simple paths in the accessibility digraph, shifting, and gluing colourings
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W : Finset α} {c : α → ℕ}

theorem rtg_mono {β : Type*} {R S : β → β → Prop} (h : ∀ a b, R a b → S a b) {a b : β}
    (p : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b := by
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (h _ _ s)

/-- `u` has no neighbour in class `j` -/
def Movable (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (u : α) (j : ℕ) : Prop :=
  ∀ w ∈ W, c w = j → ¬ F.Adj u w

/-- the accessibility digraph on the classes -/
def Arc (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∃ u ∈ W, c u = i ∧ Movable F W c u j

/-- `RA R r s i`: a path without repetition from `i` to `r`, with node set `s` -/
inductive RA (R : ℕ → ℕ → Prop) (r : ℕ) : Finset ℕ → ℕ → Prop
  | root : RA R r {r} r
  | step {s i j} : R i j → i ∉ s → RA R r s j → RA R r (insert i s) i

theorem RA.start_mem {R : ℕ → ℕ → Prop} {r s i} (h : RA R r s i) : i ∈ s := by
  cases h with
  | root => exact mem_singleton_self _
  | step => exact mem_insert_self _ _

theorem RA.reach {R : ℕ → ℕ → Prop} {r s i} (h : RA R r s i) :
    ∀ x ∈ s, Relation.ReflTransGen R x r := by
  induction h with
  | root =>
    intro x hx
    rw [mem_singleton.1 hx]
  | step hR _ h ih =>
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact (ih _ h.start_mem).head hR
    · exact ih x hx

theorem RA.suffix {R : ℕ → ℕ → Prop} {r s j} (h : RA R r s j) :
    ∀ i ∈ s, ∃ s' ⊆ s, RA R r s' i := by
  induction h with
  | root =>
    intro i hi
    rw [mem_singleton.1 hi]
    exact ⟨_, Subset.refl _, .root⟩
  | step hR hn h ih =>
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact ⟨_, Subset.refl _, .step hR hn h⟩
    · obtain ⟨s', hs, h'⟩ := ih i hi
      exact ⟨s', hs.trans (subset_insert _ _), h'⟩

theorem RA.of_reach {R : ℕ → ℕ → Prop} {r i} (h : Relation.ReflTransGen R i r) :
    ∃ s, RA R r s i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .root⟩
  | @head a b hab _ ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases ha : a ∈ s
    · obtain ⟨s', _, h'⟩ := hs.suffix a ha
      exact ⟨s', h'⟩
    · exact ⟨_, .step hab ha hs⟩

/-- arcs of a path never point to its start, so they need to be preserved only away from it -/
theorem RA.congr {R R' : ℕ → ℕ → Prop} {r s i} (h : RA R r s i)
    (hR : ∀ a ∈ s, ∀ b ∈ s, b ≠ i → R a b → R' a b) : RA R' r s i := by
  induction h with
  | root => exact .root
  | @step s i j hij hn h ih =>
    refine .step (hR i (mem_insert_self _ _) j (mem_insert_of_mem h.start_mem) ?_ hij) hn
      (ih fun a ha b hb _ hab => hR a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) ?_ hab)
    · exact fun e => hn (e ▸ h.start_mem)
    · exact fun e => hn (e ▸ hb)

/-- moving one vertex along each arc of a path from `i` to `r` -/
theorem shift {m r : ℕ} (hp : Proper F W c) (hm : ∀ v ∈ W, c v < m) {s : Finset ℕ} {i : ℕ}
    (h : RA (Arc F W c) r s i) (hs : ∀ t ∈ s, t < m) :
    ∃ c' : α → ℕ, Proper F W c' ∧ (∀ v ∈ W, c' v < m) ∧
      (∀ t, (cls W c' t).card + (if t = i then 1 else 0)
        = (cls W c t).card + (if t = r then 1 else 0)) ∧
      (∀ v, c v ∉ s → c' v = c v) ∧ (∀ v, c v ∈ s → c' v ∈ s) ∧ (∀ v, c' v = i → c v = i) := by
  induction h with
  | root => exact ⟨c, hp, hm, fun _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ h => h⟩
  | @step s i j hij hn h ih =>
    obtain ⟨hne, u, huW, hcu, hmov⟩ := hij
    obtain ⟨c1, hp1, hm1, hcard, hout, hin, hstart⟩ := ih fun t ht => hs t (mem_insert_of_mem ht)
    have hju : j ∈ s := h.start_mem
    have hu1 : c1 u = i := by rw [hout u (hcu ▸ hn), hcu]
    set c' := Function.update c1 u j with hc'
    have at_u : c' u = j := Function.update_self _ _ _
    have off : ∀ v, v ≠ u → c' v = c1 v := fun v hv => Function.update_of_ne hv _ _
    have nb : ∀ w ∈ W, c1 w = j → ¬ F.Adj u w := fun w hw hcw => hmov w hw (hstart w hcw)
    refine ⟨c', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      by_cases hau : a = u
      · subst a
        have hbu : b ≠ u := fun e => (e ▸ hab).ne rfl
        rw [at_u, off b hbu]
        exact fun e => nb b hb e.symm hab
      by_cases hbu : b = u
      · subst b
        rw [at_u, off a hau]
        exact fun e => nb a ha e hab.symm
      rw [off a hau, off b hbu]
      exact hp1 a ha b hb hab
    · intro v hv
      by_cases hvu : v = u
      · rw [hvu, at_u]; exact hs j (mem_insert_of_mem hju)
      · rw [off v hvu]; exact hm1 v hv
    · intro t
      have key : (cls W c' t).card + (if t = i then 1 else 0)
          = (cls W c1 t).card + (if t = j then 1 else 0) := by
        by_cases hti : t = i
        · have e : cls W c' t = (cls W c1 t).erase u := by
            ext v
            rw [mem_erase, mem_cls, mem_cls]
            by_cases hvu : v = u
            · subst v
              rw [at_u, hti]
              exact ⟨fun h => absurd h.2.symm hne, fun h => absurd rfl h.1⟩
            · rw [off v hvu]; simp [hvu]
          have hmem : u ∈ cls W c1 t := mem_cls.2 ⟨huW, hti ▸ hu1⟩
          rw [e, if_pos hti, if_neg (show t ≠ j from hti ▸ hne), card_erase_add_one hmem]
          omega
        by_cases htj : t = j
        · have e : cls W c' t = insert u (cls W c1 t) := by
            ext v
            rw [mem_insert, mem_cls, mem_cls]
            by_cases hvu : v = u
            · subst v; simp [at_u, htj, huW]
            · rw [off v hvu]; simp [hvu]
          have hnm : u ∉ cls W c1 t := fun h => hti ((mem_cls.1 h).2 ▸ hu1)
          rw [e, card_insert_of_notMem hnm, if_neg hti, if_pos htj]
        · have e : cls W c' t = cls W c1 t := by
            ext v
            rw [mem_cls, mem_cls]
            by_cases hvu : v = u
            · subst v
              rw [at_u, hu1]
              exact ⟨fun h => absurd h.2.symm htj, fun h => absurd h.2.symm hti⟩
            · rw [off v hvu]
          rw [e, if_neg hti, if_neg htj]
      rw [key]
      exact hcard t
    · intro v hv
      rw [mem_insert, not_or] at hv
      have hvu : v ≠ u := fun e => hv.1 (e ▸ hcu)
      rw [off v hvu, hout v hv.2]
    · intro v hv
      by_cases hvu : v = u
      · rw [hvu, at_u]; exact mem_insert_of_mem hju
      rw [off v hvu]
      rcases mem_insert.1 hv with hv | hv
      · rw [hout v (hv ▸ hn), hv]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hin v hv)
    · intro v hv
      by_cases hvu : v = u
      · rw [hvu, at_u] at hv; exact absurd hv.symm hne
      rw [off v hvu] at hv
      by_cases hcv : c v ∈ s
      · exact absurd (hv ▸ hin v hcv) hn
      · rwa [hout v hcv] at hv

/-- Glue a colouring `cA` of `W ∖ Y` using the colours `J` with a colouring `d` of `Y` using `q`
further colours, renamed by `e`. -/
theorem glue {m q : ℕ} {J : Finset ℕ} {Y : Finset α} {cA d : α → ℕ} (hY : Y ⊆ W)
    (hJ : J ⊆ range m) (hq : q + J.card = m) (hA : Proper F (W \ Y) cA)
    (hAJ : ∀ v ∈ W \ Y, cA v ∈ J) (hd : Proper F Y d) (hdq : ∀ v ∈ Y, d v < q) :
    ∃ (c' : α → ℕ) (e : ℕ → ℕ), (∀ n < q, e n < m ∧ e n ∉ J) ∧
      (∀ i < m, i ∉ J → ∃ n < q, e n = i) ∧ (∀ v ∈ W, c' v < m) ∧ Proper F W c' ∧
      (∀ v ∈ Y, c' v = e (d v)) ∧ (∀ i ∈ J, cls W c' i = cls (W \ Y) cA i) ∧
      (∀ n < q, cls W c' (e n) = cls Y d n) := by
  have hcard : (range m \ J).card = q := by
    rw [card_sdiff_of_subset hJ, card_range]; omega
  let f := (range m \ J).orderEmbOfFin hcard
  let e : ℕ → ℕ := fun n => if h : n < q then f ⟨n, h⟩ else 0
  have he : ∀ n < q, e n ∈ range m \ J := fun n hn => by
    simp only [e, dif_pos hn]; exact orderEmbOfFin_mem _ _ _
  have he' : ∀ n < q, e n < m ∧ e n ∉ J := fun n hn => by
    have := mem_sdiff.1 (he n hn); exact ⟨mem_range.1 this.1, this.2⟩
  have einj : ∀ a < q, ∀ b < q, e a = e b → a = b := by
    intro a ha b hb hab
    simp only [e, dif_pos ha, dif_pos hb] at hab
    exact Fin.mk.inj (f.injective hab)
  have esurj : ∀ i < m, i ∉ J → ∃ n < q, e n = i := by
    intro i hi hiJ
    have : i ∈ Set.range f := by
      rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 hi, hiJ⟩)
    obtain ⟨⟨n, hn⟩, h⟩ := this
    exact ⟨n, hn, by simpa only [e, dif_pos hn] using h⟩
  let c' : α → ℕ := fun v => if v ∈ Y then e (d v) else cA v
  have inY : ∀ v ∈ Y, c' v = e (d v) := fun v hv => if_pos hv
  have outY : ∀ v, v ∉ Y → c' v = cA v := fun v hv => if_neg hv
  have colJ : ∀ v ∈ W, v ∉ Y → c' v ∈ J := fun v hv hvY => by
    rw [outY v hvY]; exact hAJ v (mem_sdiff.2 ⟨hv, hvY⟩)
  have colN : ∀ v ∈ Y, c' v ∉ J := fun v hv => by rw [inY v hv]; exact (he' _ (hdq v hv)).2
  refine ⟨c', e, he', esurj, ?_, ?_, inY, ?_, ?_⟩
  · intro v hv
    by_cases hvY : v ∈ Y
    · rw [inY v hvY]; exact (he' _ (hdq v hvY)).1
    · exact mem_range.1 (hJ (colJ v hv hvY))
  · intro a ha b hb hab heq
    by_cases haY : a ∈ Y
    · by_cases hbY : b ∈ Y
      · rw [inY a haY, inY b hbY] at heq
        exact hd a haY b hbY hab (einj _ (hdq a haY) _ (hdq b hbY) heq)
      · exact colN a haY (heq ▸ colJ b hb hbY)
    · by_cases hbY : b ∈ Y
      · exact colN b hbY (heq ▸ colJ a ha haY)
      · rw [outY a haY, outY b hbY] at heq
        exact hA a (mem_sdiff.2 ⟨ha, haY⟩) b (mem_sdiff.2 ⟨hb, hbY⟩) hab heq
  · intro i hi
    ext v
    rw [mem_cls, mem_cls, mem_sdiff]
    by_cases hvY : v ∈ Y
    · constructor
      · rintro ⟨_, h⟩; exact absurd (h ▸ hi) (colN v hvY)
      · rintro ⟨⟨_, h⟩, _⟩; exact absurd hvY h
    · rw [outY v hvY]; simp [hvY]
  · intro n hn
    ext v
    rw [mem_cls, mem_cls]
    constructor
    · rintro ⟨hv, h⟩
      by_cases hvY : v ∈ Y
      · rw [inY v hvY] at h
        exact ⟨hvY, einj _ (hdq v hvY) n hn h⟩
      · exact absurd (h ▸ colJ v hv hvY) (he' n hn).2
    · rintro ⟨hv, h⟩
      exact ⟨hY hv, by rw [inY v hv, h]⟩

/-- the degree is the sum of the degrees into the classes -/
theorem deg_eq_sum {m : ℕ} {S : Finset α} (h : ∀ v ∈ S, c v < m) (y : α) :
    deg F S y = ∑ j ∈ range m, ((cls S c j).filter (F.Adj y)).card := by
  unfold deg
  rw [card_eq_sum_card_fiberwise (f := c) (t := range m)
    (fun v hv => mem_coe.2 (mem_range.2 (h v (mem_filter.1 hv).1)))]
  refine sum_congr rfl fun j _ => ?_
  unfold cls
  rw [filter_filter, filter_filter]
  exact congrArg card (filter_congr fun _ _ => and_comm)

/-- double counting of edges between two sets -/
theorem sum_nb_comm (A B : Finset α) :
    ∑ y ∈ A, (B.filter (F.Adj y)).card = ∑ z ∈ B, (A.filter (F.Adj z)).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by simp only [F.adj_comm]

end CliqueFactors
