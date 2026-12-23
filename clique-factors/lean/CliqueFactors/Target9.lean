import CliqueFactors.LiZhang.Chain

/-!
# Target 9: the Li–Zhang theorem (the triangle case of Balogh–Kostochka–Treglown)

Mingkai Li and Lin-Peng Zhang, arXiv:2612.07708.  This formalizes the undirected case of their
argument, so that `LiZhang_r3` holds and Theorem C becomes unconditional.
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} {ρ : V → ℕ}

/-- the degree-sequence condition in counting form; it is preserved by adding edges -/
structure Seq (G : SimpleGraph V) (m : ℕ) : Prop where
  low : ∀ i, i + 1 < m → (univ.filter fun v => deg G univ v < m + i + 1).card ≤ i
  high : (univ.filter fun v => deg G univ v < 2 * m).card ≤ m
  mid : (univ.filter fun v => deg G univ v + 1 < 2 * m).card ≤ m - 1

theorem Seq.mono {H : SimpleGraph V} (h : Seq G m) (le : G ≤ H) : Seq H m := by
  have d : ∀ v, deg G univ v ≤ deg H univ v := fun v =>
    card_le_card (monotone_filter_right _ fun _ _ a => le a)
  refine ⟨fun i hi => le_trans ?_ (h.low i hi), le_trans ?_ h.high, le_trans ?_ h.mid⟩
  · exact card_le_card (monotone_filter_right _ fun v _ a => (d v).trans_lt a)
  · exact card_le_card (monotone_filter_right _ fun v _ a => (d v).trans_lt a)
  · exact card_le_card
      (monotone_filter_right _ fun v _ a => lt_of_le_of_lt (Nat.add_le_add_right (d v) 1) a)

theorem exists_ranked (h : Seq G m) : ∃ ρ : V → ℕ, Ranked G m ρ := by
  obtain ⟨e, mono⟩ := exists_sorted (fun v => deg G univ v) (Fintype.card V) rfl
  set ρ : V → ℕ := fun v => (e.symm v).val with hρ
  have inj : Function.Injective ρ := fun a b hab => e.symm.injective (Fin.val_injective hab)
  have mo : ∀ a b, ρ a ≤ ρ b → deg G univ a ≤ deg G univ b := by
    intro a b hab
    have := mono (show e.symm a ≤ e.symm b from hab)
    simpa using this
  have below : ∀ x, (univ.filter fun v => ρ v < ρ x).card = ρ x := by
    intro x
    have : (univ.filter fun v => ρ v < ρ x) = (Iio (e.symm x)).map e.toEmbedding := by
      ext v
      rw [mem_filter, mem_map_equiv, mem_Iio]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [this, card_map, Fin.card_Iio]
  have big : ∀ (x : V) (d : ℕ), (univ.filter fun v => deg G univ v < d).card ≤ ρ x →
      d ≤ deg G univ x := by
    intro x d hc
    by_contra c
    have : (univ.filter fun v => ρ v < ρ x + 1) ⊆ univ.filter fun v => deg G univ v < d := by
      intro v hv
      have := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt (mo v x (by omega)) (by omega)⟩
    have eq : (univ.filter fun v => ρ v < ρ x + 1) = insert x (univ.filter fun v => ρ v < ρ x) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hv
        rcases Nat.lt_or_ge (ρ v) (ρ x) with c | c
        · exact Or.inr c
        · exact Or.inl (inj (by omega))
      · rintro (e' | e')
        · rw [e']; omega
        · omega
    have := card_le_card this
    rw [eq, card_insert_of_notMem (by simp), below] at this
    omega
  refine ⟨ρ, inj, fun a b hab => mo a b hab.le, below, fun x => (e.symm x).isLt, ?_, ?_, ?_⟩
  · intro x hx
    exact big x _ (h.low _ hx)
  · intro x hx
    exact big x _ (h.high.trans hx)
  · intro x hx
    have := h.mid
    have := big x (2 * m - 1) (le_trans (card_le_card
      (monotone_filter_right _ fun v _ a => by omega)) (show
        (univ.filter fun v => deg G univ v + 1 < 2 * m).card ≤ ρ x by omega))
    omega

/-- a factor minus one triangle is a near-perfect tiling -/
theorem tiling_of_factor {H : SimpleGraph V} {ι : Type*} [Fintype ι]
    (hm : Fintype.card ι + 1 = m) (hV : Fintype.card V = 3 * m) {P : Finset (Finset V)}
    (hP : ∀ s ∈ P, H.IsNClique 3 s) (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hu : P.biUnion id = univ) (s0 : Finset V) (hs0 : s0 ∈ P)
    (hG : ∀ s ∈ P, s ≠ s0 → IsC G s) :
    ∃ f : V → Option ι, Valid G f ∧ cl f none = s0 := by
  have cP : P.card = m := by
    have h := card_biUnion hd
    rw [hu, card_univ, hV] at h
    rw [sum_congr rfl fun s hs => show (id s).card = 3 from (hP s hs).card_eq, sum_const,
      smul_eq_mul] at h
    omega
  have ce : Fintype.card ↥(P.erase s0) = Fintype.card ι := by
    rw [Fintype.card_coe, card_erase_of_mem hs0]; omega
  let lab := Fintype.equivOfCardEq ce
  have ex : ∀ v, ∃ s ∈ P, v ∈ s := fun v => by
    have : v ∈ P.biUnion id := by rw [hu]; exact mem_univ _
    exact mem_biUnion.1 this
  choose blk bP bv using ex
  have uniq : ∀ v, ∀ s ∈ P, v ∈ s → blk v = s := by
    intro v s hs hv
    by_contra c
    exact disjoint_left.1 (hd (mem_coe.2 (bP v)) (mem_coe.2 hs) c) (bv v) hv
  set f : V → Option ι := fun v =>
    if h : blk v = s0 then none else some (lab ⟨blk v, mem_erase.2 ⟨h, bP v⟩⟩) with hf
  have e0 : cl f none = s0 := by
    ext v
    rw [mem_cl]
    simp only [hf]
    constructor
    · intro h
      by_cases c : blk v = s0
      · exact c ▸ bv v
      · rw [dif_neg c] at h; exact absurd h (by simp)
    · intro h
      rw [dif_pos (uniq v s0 hs0 h)]
  have e1 : ∀ q, cl f (some q) = (lab.symm q).1 := by
    intro q
    obtain ⟨ne, mP⟩ := mem_erase.1 (lab.symm q).2
    ext v
    rw [mem_cl]
    simp only [hf]
    constructor
    · intro h
      by_cases c : blk v = s0
      · rw [dif_pos c] at h; exact absurd h (by simp)
      rw [dif_neg c] at h
      have := Option.some_injective _ h
      have : (lab.symm q).1 = blk v := by rw [← this, Equiv.symm_apply_apply]
      rw [this]; exact bv v
    · intro h
      have b := uniq v _ mP h
      have c : blk v ≠ s0 := b ▸ ne
      rw [dif_neg c]
      have : (⟨blk v, mem_erase.2 ⟨c, bP v⟩⟩ : ↥(P.erase s0)) = lab.symm q := Subtype.ext b
      rw [this, Equiv.apply_symm_apply]
  refine ⟨f, ⟨fun c => ?_, fun q => ?_⟩, e0⟩
  · match c with
    | none => rw [e0]; exact (hP s0 hs0).card_eq
    | some q => rw [e1]; exact (hP _ (mem_erase.1 (lab.symm q).2).2).card_eq
  · rw [e1]
    exact hG _ (mem_erase.1 (lab.symm q).2).2 (mem_erase.1 (lab.symm q).2).1

/-- the main argument, for a graph carrying a near-perfect tiling -/
theorem no_counterexample {ι : Type*} [Fintype ι] (hR : Ranked G m ρ)
    (hm : Fintype.card ι + 1 = m) (hm2 : 2 ≤ m) (hfac : ¬ HasCliqueFactor G 3)
    (hex : ∃ f : V → Option ι, Valid G f) : False := by
  obtain ⟨f1, v1, high1⟩ := lemma33 hR hm hm2 hfac hex
  set S := univ.filter fun g : V → Option ι => Valid G g ∧ ∀ u ∈ cl g none,
    2 * m ≤ deg G univ u with hS
  have mS : ∀ g, g ∈ S ↔ Valid G g ∧ ∀ u ∈ cl g none, 2 * m ≤ deg G univ u := fun g => by
    rw [hS, mem_filter]; exact and_iff_right (mem_univ _)
  obtain ⟨g1, hg1, min1⟩ := exists_min_image S (fun g => (lowT G m g).card)
    ⟨f1, (mS _).2 ⟨v1, high1⟩⟩
  set t := (lowT G m g1).card with ht
  set T := S.filter fun g => (lowT G m g).card = t with hT
  obtain ⟨g2, hg2, max2⟩ := exists_max_image T (psi G m ρ) ⟨g1, mem_filter.2 ⟨hg1, ht.symm⟩⟩
  set s := psi G m ρ g2 with hs
  have min_t : ∀ g : V → Option ι, ∀ s', Good G m ρ (lowT G m g).card s' g →
      t ≤ (lowT G m g).card := fun g _ h => min1 g ((mS _).2 ⟨h.valid, h.high⟩)
  have max_s : ∀ g : V → Option ι, Good G m ρ t (psi G m ρ g) g → psi G m ρ g ≤ s :=
    fun g h => max2 g (mem_filter.2 ⟨(mS _).2 ⟨h.valid, h.high⟩, h.t⟩)
  obtain ⟨g2S, g2t⟩ := mem_filter.1 hg2
  have G0 : Good G m ρ t s g2 := ⟨((mS _).1 g2S).1, ((mS _).1 g2S).2, g2t, hs.symm⟩
  obtain ⟨g, hg, R, Rlow, u, hu, Nu⟩ := lemma35 hm hfac G0
  have hf := hg.valid
  have Hu := hg.high u hu
  -- the top vertex of `R`
  have Rne : (cl g (some R)).Nonempty := card_pos.1 (by rw [hf.1]; omega)
  obtain ⟨x, hx, xmax⟩ := exists_max_image (cl g (some R)) ρ Rne
  have lx : deg G univ x < 2 * m := mem_lowT.1 Rlow x hx
  obtain ⟨p, q, n1, n2, n3, hU⟩ := split_three (card_uncovered hf) hu
  have Hp := hg.high p (by rw [hU]; simp)
  have Hq := hg.high q (by rw [hU]; simp)
  have fu : g u = none := mem_cl.1 hu
  have fx : g x = some R := mem_cl.1 hx
  have eC := sw_some (f := g) fu fx
  have U' : cl (sw g u x) none = {p, q, x} := sw_U hU n1 n2 fx
  have rxu := rank_lt_of_low hR lx Hu
  have xp : x ≠ p := (ne_of_U hU (a := p) (by simp) fx).symm
  have xq : x ≠ q := (ne_of_U hU (a := q) (by simp) fx).symm
  have below : ∀ v ∈ (cl g (some R)).erase x, ρ v < ρ x := fun v hv => by
    obtain ⟨vx, hv⟩ := mem_erase.1 hv
    have := xmax v hv
    have : ρ v ≠ ρ x := fun e => vx (hR.inj e)
    omega
  have st : State G m ρ R p q (sw g u x) x := by
    refine ⟨sw_valid hf fu fx fun z hz _ => Nu z hz, ?_, xp, xq, n3, lx, Hp, Hq, ?_, ?_⟩
    · rw [U']; ext v; simp only [mem_insert, mem_singleton]; tauto
    · exact ⟨u, by rw [eC]; exact mem_insert_self _ _, Hu⟩
    · have : (cl g (some R)).erase x ⊆ (cl (sw g u x) (some R)).filter fun v => ρ v < ρ x := by
        intro v hv
        exact mem_filter.2 ⟨by rw [eC]; exact mem_insert_of_mem hv, below v hv⟩
      refine le_trans ?_ (card_le_card this)
      rw [card_erase_of_mem hx, hf.1]
  -- `t` drops by one and `Ψ` by the rank of `x`
  have other : ∀ Q, Q ≠ R → cl (sw g u x) (some Q) = cl g (some Q) := sw_other fu fx
  have Rn : R ∉ lowT G m (sw g u x) := fun c => by
    have := mem_lowT.1 c u (by rw [eC]; exact mem_insert_self _ _)
    omega
  have lowE : lowT G m (sw g u x) = (lowT G m g).erase R := by
    ext Q
    rw [mem_erase]
    by_cases e : Q = R
    · rw [e]; exact iff_of_false Rn fun c => c.1 rfl
    · rw [and_iff_right e, mem_lowT, mem_lowT, other Q e]
  have tT : (lowT G m (sw g u x)).card + 1 = t := by
    rw [lowE, card_erase_add_one Rlow]; exact hg.t
  have supR : (cl g (some R)).sup ρ = ρ x :=
    le_antisymm (Finset.sup_le xmax) (le_sup hx)
  have psiT : psi G m ρ (sw g u x) + ρ x = s := by
    rw [← hg.s]
    unfold psi
    rw [lowE, ← supR, ← sum_erase_add _ _ Rlow]
    congr 1
    exact sum_congr rfl fun Q e => by rw [other Q (mem_erase.1 e).1]
  -- choose the first exchange by Lemma 4.1
  obtain ⟨Q, QR, big⟩ := lemma41 hR hm hfac st
  have hv := st.valid
  have card3 := hv.1 (some Q)
  have fxn : sw g u x x = none := mem_cl.1 (st.hU ▸ by simp)
  have gt : ∀ v ∈ cl (sw g u x) (some Q), ¬ ρ v < ρ x → ρ x < ρ v := by
    intro v hv' c
    have : ρ v ≠ ρ x := fun e => by
      have := hR.inj e
      rw [this, mem_cl, fxn] at hv'
      exact absurd hv' (by simp)
    omega
  have split := card_filter_add_card_filter_not (s := cl (sw g u x) (some Q))
    (fun v => ρ v < ρ x)
  have d3 : deg G (cl (sw g u x) (some Q)) x ≤ 3 := deg_le3 hv _ _
  have fin : ∀ y ∈ cl (sw g u x) (some Q), (∀ z ∈ cl (sw g u x) (some Q), z ≠ y → G.Adj x z) →
      ρ x < ρ y → ∀ z ∈ cl (sw g u x) (some Q), z ≠ y → ρ x < ρ z → False := by
    intro y hy hadj lt z hz zy ltz
    have := (chain (C := R) (p := p) (q := q) hR hm hfac min_t max_s _ (sw g u x) x rfl st tT
      (by omega) Q QR y hy hadj lt).2 z hz zy
    omega
  by_cases d : 3 ≤ deg G (cl (sw g u x) (some Q)) x
  · have N := adj_of_deg3 hv d
    have : 1 < ((cl (sw g u x) (some Q)).filter fun v => ¬ ρ v < ρ x).card := by omega
    obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.1 this
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    obtain ⟨z1, z2⟩ := mem_filter.1 hz
    exact fin y y1 (fun w hw _ => N w hw) (gt y y1 y2) z z1 yz.symm (gt z z1 z2)
  · obtain ⟨y, hy, hadj⟩ := deg_ge_two (G := G) (v := x) card3
      (show 2 ≤ deg G (cl (sw g u x) (some Q)) x by omega)
    have c0 : ((cl (sw g u x) (some Q)).filter fun v => ρ v < ρ x) = ∅ :=
      card_eq_zero.1 (by omega)
    have all : ∀ v ∈ cl (sw g u x) (some Q), ρ x < ρ v := fun v hv' => by
      refine gt v hv' fun c => ?_
      have : v ∈ (cl (sw g u x) (some Q)).filter fun v => ρ v < ρ x := mem_filter.2 ⟨hv', c⟩
      rw [c0] at this
      exact absurd this (notMem_empty _)
    obtain ⟨z, hz, zy⟩ := exists_mem_ne (show 1 < (cl (sw g u x) (some Q)).card by omega) y
    exact fin y hy hadj (all y hy) z hz zy (all z hz)

/-- the Li–Zhang theorem in counting form -/
theorem factor_of_seq (hV : Fintype.card V = 3 * m) (h : Seq G m) : HasCliqueFactor G 3 := by
  by_contra hfac
  -- an edge-maximal counterexample
  set S := univ.filter fun H : SimpleGraph V => G ≤ H ∧ ¬ HasCliqueFactor H 3 with hS
  obtain ⟨H, hH, max⟩ := exists_max_image S (fun H => H.edgeSet.ncard)
    ⟨G, mem_filter.2 ⟨mem_univ _, le_rfl, hfac⟩⟩
  obtain ⟨_, le, nf⟩ := mem_filter.1 hH
  have hsq := h.mono le
  -- `m = 0`
  rcases Nat.eq_zero_or_pos m with m0 | mpos
  · refine nf ⟨∅, by simp, by simp, ?_⟩
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by omega)
    exact Subsingleton.elim _ _
  -- `H` is not complete
  have nc : ∃ a b, a ≠ b ∧ ¬ H.Adj a b := by
    by_contra c
    push Not at c
    obtain ⟨e⟩ : Nonempty (V ≃ Fin m × Fin 3) :=
      ⟨Fintype.equivOfCardEq (by simp [hV, mul_comm])⟩
    refine nf ⟨univ.image fun i : Fin m => univ.image fun j : Fin 3 => e.symm (i, j), ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, _, rfl⟩ := mem_image.1 hs
      refine ⟨fun a _ b _ hab => c a b hab, ?_⟩
      rw [card_image_of_injective _ fun a b h => by
        simpa using e.symm.injective h]
      simp
    · intro s hs t ht hst
      obtain ⟨i, _, rfl⟩ := mem_image.1 (mem_coe.1 hs)
      obtain ⟨j, _, rfl⟩ := mem_image.1 (mem_coe.1 ht)
      refine disjoint_left.2 fun v hv hv' => hst ?_
      obtain ⟨a, _, rfl⟩ := mem_image.1 hv
      obtain ⟨b, _, hb⟩ := mem_image.1 hv'
      have := e.symm.injective hb
      have h1 : j = i := (Prod.ext_iff.1 this).1
      rw [h1]
    · ext v
      simp only [mem_univ, iff_true, mem_biUnion, id_eq]
      refine ⟨univ.image fun j : Fin 3 => e.symm ((e v).1, j),
        mem_image_of_mem _ (mem_univ _), mem_image.2 ⟨(e v).2, mem_univ _, by simp⟩⟩
  obtain ⟨a, b, ab, nab⟩ := nc
  -- adding the edge `ab` gives a factor
  set H' := H ⊔ SimpleGraph.edge a b with hH'
  have hab : H'.Adj a b := by
    rw [hH', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ab⟩
  have fac' : HasCliqueFactor H' 3 := by
    by_contra c
    have m' := max H' (mem_filter.2 ⟨mem_univ _, le.trans le_sup_left, c⟩)
    refine absurd m' (not_le.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
    refine (Set.ssubset_iff_of_subset (SimpleGraph.edgeSet_mono le_sup_left)).2 ⟨s(a, b), ?_, ?_⟩
    · exact hab
    · exact nab
  obtain ⟨P, hP, hd, hu⟩ := fac'
  have inH : ∀ x y, H'.Adj x y → ¬ H.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y h1 h2
    rw [hH', SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · exact h1.1
  -- the triangle of `P` using the new edge
  obtain ⟨s0, hs0, a0, b0⟩ : ∃ s ∈ P, a ∈ s ∧ b ∈ s := by
    by_contra c
    refine nf ⟨P, fun s hs => ⟨fun x hx y hy hxy => ?_, (hP s hs).card_eq⟩, hd, hu⟩
    by_contra n
    rcases inH x y ((hP s hs).isClique hx hy hxy) n with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact c ⟨s, hs, e1 ▸ hx, e2 ▸ hy⟩
    · exact c ⟨s, hs, e2 ▸ hy, e1 ▸ hx⟩
  have others : ∀ s ∈ P, s ≠ s0 → IsC H s := by
    intro s hs ne x hx y hy hxy
    by_contra n
    have dis := hd (mem_coe.2 hs) (mem_coe.2 hs0) ne
    rcases inH x y ((hP s hs).isClique hx hy hxy) n with ⟨e1, _⟩ | ⟨e1, _⟩
    · exact disjoint_left.1 dis (e1 ▸ hx) a0
    · exact disjoint_left.1 dis (e1 ▸ hx) b0
  have hm : Fintype.card (Fin (m - 1)) + 1 = m := by rw [Fintype.card_fin]; omega
  obtain ⟨f, fv, fU⟩ := tiling_of_factor (G := H) (ι := Fin (m - 1)) hm hV hP hd hu s0 hs0 others
  rcases Nat.lt_or_ge m 2 with m1 | m2
  · -- `m = 1`: two vertices have degree two
    have m1' : m = 1 := by omega
    have s0u : s0 = univ := eq_univ_of_card s0 (by rw [(hP s0 hs0).card_eq]; omega)
    have few := hsq.high
    obtain ⟨c, _, cne⟩ : ∃ c ∈ (univ : Finset V), c ∉ ({a, b} : Finset V) := by
      refine exists_mem_notMem_of_card_lt_card ?_
      rw [card_pair ab, card_univ, hV, m1']; omega
    have full : ∀ x, 2 ≤ deg H univ x → ∀ y, x ≠ y → H.Adj x y := by
      intro x hx y hxy
      have : univ.filter (H.Adj x) = univ.erase x := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · exact mem_erase.2 ⟨(mem_filter.1 hz).2.ne', mem_univ _⟩
        · rw [card_erase_of_mem (mem_univ _), card_univ, hV, m1']; exact hx
      have : y ∈ univ.filter (H.Adj x) := by
        rw [this]; exact mem_erase.2 ⟨hxy.symm, mem_univ _⟩
      exact (mem_filter.1 this).2
    have da : deg H univ a < 2 ∨ deg H univ b < 2 := by
      by_contra c'
      exact nab (full a (by omega) b ab)
    have dc : deg H univ c < 2 := by
      by_contra c'
      rcases da with d | d
      · have others2 : ∀ x, x ≠ a → 2 ≤ deg H univ x := by
          intro x hx
          by_contra c''
          have := card_le_card (show ({a, x} : Finset V) ⊆
              univ.filter fun v => deg H univ v < 2 * m by
            intro z hz
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rcases mem_insert.1 hz with hz | hz
            · rw [hz]; omega
            · rw [mem_singleton.1 hz]; omega)
          rw [card_pair hx.symm] at this
          omega
        have bc : b ≠ c := fun e => cne (by simp [e])
        have ac : a ≠ c := fun e => cne (by simp [e])
        have h1 := full b (others2 b ab.symm)
        have h2 := full c (by omega)
        have : univ.filter (H.Adj a) = ∅ → False := fun e => by
          have : c ∈ univ.filter (H.Adj a) := mem_filter.2 ⟨mem_univ _, (h2 a ac.symm).symm⟩
          rw [e] at this
          exact absurd this (notMem_empty _)
        exact nab (h1 a ab.symm).symm
      · have others2 : ∀ x, x ≠ b → 2 ≤ deg H univ x := by
          intro x hx
          by_contra c''
          have := card_le_card (show ({b, x} : Finset V) ⊆
              univ.filter fun v => deg H univ v < 2 * m by
            intro z hz
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rcases mem_insert.1 hz with hz | hz
            · rw [hz]; omega
            · rw [mem_singleton.1 hz]; omega)
          rw [card_pair hx.symm] at this
          omega
        exact nab (full a (others2 a ab) b ab)
    have := card_le_card (show (if deg H univ a < 2 then ({a, c} : Finset V) else {b, c}) ⊆
        univ.filter fun v => deg H univ v < 2 * m by
      intro z hz
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      split_ifs at hz with d
      · rcases mem_insert.1 hz with hz | hz
        · rw [hz]; omega
        · rw [mem_singleton.1 hz]; omega
      · rcases mem_insert.1 hz with hz | hz
        · rw [hz]; have := da.resolve_left d; omega
        · rw [mem_singleton.1 hz]; omega)
    have ac : a ≠ c := fun e => cne (by simp [e])
    have bc : b ≠ c := fun e => cne (by simp [e])
    split_ifs at this <;> rw [card_pair (by assumption)] at this <;> omega
  · obtain ⟨ρ, hR⟩ := exists_ranked hsq
    exact no_counterexample hR hm m2 nf ⟨f, fv⟩

end LiZhang

open Finset in
open scoped Classical in
/-- **The Li–Zhang theorem**: the `r = 3` case of the Balogh–Kostochka–Treglown conjecture -/
theorem liZhang_r3.{u} : LiZhang_r3.{u} := by
  intro W _ G _ m e mono bkt
  classical
  have hV : Fintype.card W = 3 * m := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have dg : ∀ v, deg G univ v = G.degree v := fun v => deg_univ G v
  refine LiZhang.factor_of_seq hV ⟨?_, ?_, ?_⟩
  all_goals simp only [dg]
  · intro i hi
    have key : ∀ v, G.degree v < m + i + 1 → (e.symm v).val < i := by
      intro v hv
      by_contra c
      have h1 := bkt.1 ⟨i, by omega⟩ hi
      have h2 : G.degree (e ⟨i, by omega⟩) ≤ G.degree (e (e.symm v)) :=
        mono (show (⟨i, by omega⟩ : Fin (3 * m)) ≤ e.symm v by rw [Fin.le_def]; simpa using c)
      rw [e.apply_symm_apply] at h2
      simp only at h1
      omega
    have := card_le_card_of_injOn (s := univ.filter fun v => G.degree v < m + i + 1)
      (t := range i) (fun v => (e.symm v).val)
      (fun v hv => mem_range.2 (key v (mem_filter.1 hv).2))
      fun a _ b _ h => e.symm.injective (Fin.val_injective h)
    rwa [card_range] at this
  · rcases Nat.eq_zero_or_pos m with m0 | mpos
    · have : IsEmpty W := Fintype.card_eq_zero_iff.1 (by omega)
      simp [m0]
    have key : ∀ v, G.degree v < 2 * m → (e.symm v).val < m := by
      intro v hv
      by_contra c
      have h1 := bkt.2 ⟨m, by omega⟩ rfl
      have h2 : G.degree (e ⟨m, by omega⟩) ≤ G.degree (e (e.symm v)) :=
        mono (show (⟨m, by omega⟩ : Fin (3 * m)) ≤ e.symm v by rw [Fin.le_def]; simpa using c)
      rw [e.apply_symm_apply] at h2
      omega
    have := card_le_card_of_injOn (s := univ.filter fun v => G.degree v < 2 * m)
      (t := range m) (fun v => (e.symm v).val)
      (fun v hv => mem_range.2 (key v (mem_filter.1 hv).2))
      fun a _ b _ h => e.symm.injective (Fin.val_injective h)
    rwa [card_range] at this
  · rcases Nat.lt_or_ge m 2 with m1 | m2
    · rw [Nat.le_zero.2 (show m - 1 = 0 by omega) |> fun _ => show m - 1 = 0 by omega,
        Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro v _ hv
      have m1' : m = 1 := by omega
      have c3 : Fintype.card W = 3 := by omega
      have h1 := bkt.2 ⟨1, by omega⟩ (show 1 = m by omega)
      set w := e ⟨1, by omega⟩ with hw
      have : 0 < G.degree v := by
        by_cases c : v = w
        · rw [c]; omega
        refine (G.degree_pos_iff_exists_adj v).2 ⟨w, ?_⟩
        have eqs : G.neighborFinset w = univ.erase w := by
          refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
          · rw [SimpleGraph.mem_neighborFinset] at hz
            exact mem_erase.2 ⟨hz.ne', mem_univ _⟩
          · rw [card_erase_of_mem (mem_univ _), card_univ, G.card_neighborFinset_eq_degree]
            omega
        have : v ∈ G.neighborFinset w := by
          rw [eqs]; exact mem_erase.2 ⟨c, mem_univ _⟩
        exact ((G.mem_neighborFinset _ _).1 this).symm
      omega
    have key : ∀ v, G.degree v + 1 < 2 * m → (e.symm v).val < m - 1 := by
      intro v hv
      by_contra c
      have h1 := bkt.1 ⟨m - 2, by omega⟩ (show m - 2 + 1 < m by omega)
      have h2 : G.degree (e ⟨m - 2, by omega⟩) ≤ G.degree (e (e.symm v)) :=
        mono (show (⟨m - 2, by omega⟩ : Fin (3 * m)) ≤ e.symm v by
          rw [Fin.le_def]; simp only; omega)
      rw [e.apply_symm_apply] at h2
      simp only at h1
      omega
    have := card_le_card_of_injOn (s := univ.filter fun v => G.degree v + 1 < 2 * m)
      (t := range (m - 1)) (fun v => (e.symm v).val)
      (fun v hv => mem_range.2 (key v (mem_filter.1 hv).2))
      fun a _ b _ h => e.symm.injective (Fin.val_injective h)
    rwa [card_range] at this

/-- **Theorem C, unconditionally** -/
theorem theorem_C_unconditional {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (e : Fin (4 * m) ≃ V) (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 m e)
    (T : Finset V) (hT : T.card = m) (indep : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) :
    HasCliqueFactor G 4 :=
  theorem_C liZhang_r3 G m e he h T hT indep

end CliqueFactors
