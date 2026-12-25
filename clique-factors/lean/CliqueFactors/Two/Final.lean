import CliqueFactors.Two.Small
import CliqueFactors.Target5

/-!
# Two deficient vertices, and `m ≤ 3`: the final statements
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {V : Type*} [Fintype V]

/-- **`m = 2`, complement form**, for every class size -/
theorem twoHigh_two (k : ℕ) (F : SimpleGraph V) (hW : Fintype.card V = k * 2) (u w : V)
    (huw : u ≠ w) (hu : deg F univ u ≤ 2) (hw : deg F univ w ≤ 2)
    (hn : ∀ v, v ≠ u → v ≠ w → deg F univ v ≤ 1) : ∃ c, Equit F univ 2 k c := by
  have hWc : (univ : Finset V).card = k * 2 := by rw [card_univ, hW]
  by_cases hsw : deg F univ w ≤ 1
  · refine oneHigh 2 k F univ u hWc (by omega) fun v _ hvu => ?_
    by_cases e : v = w
    · rw [e]; omega
    · have := hn v hvu e; omega
  by_contra hno
  obtain ⟨x, hx, hxw⟩ : ∃ x ∈ univ.filter (F.Adj w), x ≠ u :=
    exists_mem_ne (by change 1 < deg F univ w; omega) u
  have hwx := (mem_filter.1 hx).2
  obtain ⟨F', g1, g2, _, g4, g5⟩ := del_edge (mem_univ w) (mem_univ x) hwx
  have hc := oneHigh 2 k F' univ u hWc (by have := g1 u; omega) fun v _ hvu => by
    have := g1 v
    by_cases e : v = w
    · rw [e]; omega
    · have := hn v hvu e; omega
  obtain ⟨S, hSW, hwS, hxS, hSk, hSi, c, p, hpr, h, hS⟩ := start (r := 0) (mem_univ w) (mem_univ x)
    hwx g4 g5 hc (by have := hn x hxw hwx.ne.symm; omega) (by omega) hno
  have hdom : ∀ y ∈ (univ : Finset V), y ∉ S → ∃ s ∈ S, F.Adj y s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hyS, hyn⟩ := hcon
    have a1 := two_le_acc h hy (hS ▸ hyS) (hS ▸ hyn)
    obtain ⟨q, a2, a3, _⟩ := h.card_bk hno
    omega
  have d1 := dom_le hSW hSi hdom
  rw [card_sdiff_of_subset hSW, hWc] at d1
  have hk0 := card_pos.2 ⟨w, hwS⟩
  by_cases huS : u ∈ S
  swap
  · have d2 := sum_deg_le (m := 2) (b := 2) hwS hSk (fun s hs hsw => by
      have := hn s (fun e => huS (e ▸ hs)) hsw; omega) hw
    omega
  have huSe : u ∈ S.erase w := mem_erase.2 ⟨huw, huS⟩
  -- every vertex outside `S` has exactly one neighbour, and it lies in `S`
  have nS : ∀ v, v ∉ S → deg F univ v ≤ 1 := fun v hv =>
    hn v (fun e => hv (e ▸ huS)) (fun e => hv (e ▸ hwS))
  have one : ∀ v, v ∉ S → ∀ a b, F.Adj v a → F.Adj v b → a = b := fun v hv a b ha hb =>
    card_le_one.1 (nS v hv) a (mem_filter.2 ⟨mem_univ _, ha⟩) b (mem_filter.2 ⟨mem_univ _, hb⟩)
  obtain ⟨y1, y2, h12, hset⟩ := card_eq_two.1 (show (univ.filter (F.Adj w)).card = 2 by
    change deg F univ w = 2; omega)
  have memw : ∀ v, F.Adj w v ↔ v = y1 ∨ v = y2 := fun v => by
    have := Finset.ext_iff.1 hset v
    simpa using this
  have a1 : F.Adj w y1 := (memw y1).2 (Or.inl rfl)
  have a2 : F.Adj w y2 := (memw y2).2 (Or.inr rfl)
  have n1 : y1 ∉ S := fun h => hSi w hwS y1 h a1
  have n2 : y2 ∉ S := fun h => hSi w hwS y2 h a2
  set K := insert y1 (insert y2 (S.erase w)) with hK
  have memK : ∀ v, v ∈ K ↔ v = y1 ∨ v = y2 ∨ (v ≠ w ∧ v ∈ S) := fun v => by
    rw [hK, mem_insert, mem_insert, mem_erase]
  have hKk : K.card = k := by
    rw [hK, card_insert_of_notMem, card_insert_of_notMem (fun h => n2 (mem_of_mem_erase h)),
      card_erase_add_one hwS, hSk]
    rw [mem_insert, not_or]
    exact ⟨h12, fun h => n1 (mem_of_mem_erase h)⟩
  have hKi : ∀ a ∈ K, ∀ b ∈ K, ¬ F.Adj a b := by
    have only : ∀ y, y ∉ S → F.Adj w y → ∀ b ∈ K, ¬ F.Adj y b := fun y hy hwy b hb hyb => by
      have e : b = w := one y hy b w hyb hwy.symm
      rcases (memK b).1 hb with e' | e' | e'
      · exact a1.ne (e.symm.trans e')
      · exact a2.ne (e.symm.trans e')
      · exact e'.1 e
    intro a ha b hb hab
    rcases (memK a).1 ha with e | e | e
    · exact only y1 n1 a1 b hb (e ▸ hab)
    · exact only y2 n2 a2 b hb (e ▸ hab)
    · rcases (memK b).1 hb with e' | e' | e'
      · exact only y1 n1 a1 a ha (e' ▸ hab.symm)
      · exact only y2 n2 a2 a ha (e' ▸ hab.symm)
      · exact hSi a e.2 b e'.2 hab
  refine hno (equit_of_class (K := K) (Y := univ \ K) (by omega) (fun v => ?_)
    (fun v hv hv' => (mem_sdiff.1 hv').2 hv) hKi hKk (equit_one ?_ ?_))
  · rw [mem_sdiff]; by_cases hv : v ∈ K <;> simp [hv]
  · rw [card_sdiff_of_subset (subset_univ _), hWc, hKk]; omega
  · intro a ha b hb hab
    have ha := (mem_sdiff.1 ha).2
    have hb := (mem_sdiff.1 hb).2
    rw [memK, not_or, not_or, not_and] at ha hb
    -- outside `K` the only vertex of `S` is `w`, whose neighbours are in `K`
    have aw : a ≠ w := fun e => ((memw b).1 (e ▸ hab)).elim hb.1 hb.2.1
    have bw : b ≠ w := fun e => ((memw a).1 (e ▸ hab.symm)).elim ha.1 ha.2.1
    have aS := ha.2.2 aw
    have bS := hb.2.2 bw
    obtain ⟨s, hs, has⟩ := hdom a (mem_univ a) aS
    exact bS (one a aS s b has hab ▸ hs)

/-- complement degree bound from a degree bound along a sorted listing -/
theorem compl_bound (G : SimpleGraph V) [DecidableRel G.Adj] {r m : ℕ}
    (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i)) {j : ℕ} (hj : j < r * m)
    {b : ℕ} (hb : b ≤ G.degree (e ⟨j, hj⟩)) (v : V) (hv : j ≤ (e.symm v).val) :
    deg Gᶜ univ v + b + 1 ≤ r * m := by
  have h1 : G.degree (e ⟨j, hj⟩) ≤ G.degree (e (e.symm v)) :=
    hmono (show (⟨j, hj⟩ : Fin (r * m)) ≤ e.symm v from hv)
  have h0 : G.degree (e (e.symm v)) = G.degree v := by rw [e.apply_symm_apply]
  have h2 := deg_compl G v
  rw [← Fintype.card_congr e, Fintype.card_fin] at h2
  omega

theorem deg_pos {F : SimpleGraph V} {v : V} : 0 < deg F univ v ↔ ∃ x, F.Adj v x := by
  unfold deg
  rw [card_pos]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (mem_filter.1 hx).2⟩,
    fun ⟨x, hx⟩ => ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩⟩

theorem factor_of_compl {G : SimpleGraph V} {r m : ℕ} (h : ∃ c, Equit Gᶜ univ m r c) :
    HasCliqueFactor G r := by
  obtain ⟨_, hc⟩ := h
  exact factor_of_hasEquitable (hasEquitable_of_equit hc)

theorem index_ne {n : ℕ} (e : Fin n ≃ V) {j : ℕ} (hj : j < n) {v : V} (hv : v ≠ e ⟨j, hj⟩) :
    (e.symm v).val ≠ j := fun h => hv (by
  rw [show (⟨j, hj⟩ : Fin n) = e.symm v from Fin.ext h.symm, e.apply_symm_apply])

/-- **Two deficient vertices, all `r` and `m`.** If `G` satisfies `BKT(r, m)` and its third smallest
degree is at least `(r - 1) m`, then `G` has a `K_r`-factor. -/
theorem bkt_two_deficient (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (hm : 1 ≤ m) (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (hbkt : BKT G r m e) (h3 : ∀ i : Fin (r * m), i.val = 2 → (r - 1) * m ≤ G.degree (e i)) :
    HasCliqueFactor G r := by
  obtain ⟨hb1, hb2⟩ := hbkt
  have hn : Fintype.card V = r * m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hW : (univ : Finset V).card = r * m := by rw [card_univ, hn]
  have h2m : 2 * m ≤ r * m := Nat.mul_le_mul_right _ hr
  have a1 : r * m = (r - 2) * m + 2 * m := by
    conv_lhs => rw [show r = (r - 2) + 2 by omega]
    rw [Nat.add_mul]
  have a2 : r * m = (r - 1) * m + m := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Nat.add_one_mul]
  have i0 : 0 < r * m := by omega
  have i1 : 1 < r * m := by omega
  refine factor_of_compl (m := m) ?_
  obtain rfl | hm2 : m = 1 ∨ 2 ≤ m := by omega
  · -- no edges in the complement
    have z : ∀ v, v ≠ e ⟨0, i0⟩ → deg Gᶜ univ v = 0 := fun v hv => by
      have := compl_bound G e hmono i1 (hb2 ⟨1, i1⟩ rfl) v (by
        have := index_ne e i0 hv; omega)
      omega
    refine hs_all V 1 Gᶜ univ r hW fun v _ => ?_
    by_cases hv : v = e ⟨0, i0⟩
    · by_contra hlt
      obtain ⟨x, hvx⟩ := deg_pos.1 (show 0 < deg Gᶜ univ v by omega)
      have h0 := z x (fun h => hvx.ne (hv.trans h.symm))
      have : 0 < deg Gᶜ univ x := deg_pos.2 ⟨v, hvx.symm⟩
      omega
    · rw [z v hv]
  have i2 : 2 < r * m := by omega
  have hne : e ⟨0, i0⟩ ≠ e ⟨1, i1⟩ := fun h => by
    have := Fin.mk.inj (e.injective h); omega
  have d0 := fun v => compl_bound G e hmono i0 (hb1 ⟨0, i0⟩ (by simp only; omega)) v (Nat.zero_le _)
  have d2 : ∀ v, v ≠ e ⟨0, i0⟩ → v ≠ e ⟨1, i1⟩ → deg Gᶜ univ v + 1 ≤ m := fun v h0 h1 => by
    have := compl_bound G e hmono i2 (h3 ⟨2, i2⟩ rfl) v (by
      have := index_ne e i0 h0; have := index_ne e i1 h1; omega)
    omega
  obtain rfl | hm3 : m = 2 ∨ 3 ≤ m := by omega
  · exact twoHigh_two r Gᶜ hn (e ⟨0, i0⟩) (e ⟨1, i1⟩) hne
      (by have := d0 (e ⟨0, i0⟩); simp only at this; omega)
      (by have := d0 (e ⟨1, i1⟩); simp only at this; omega)
      fun v h0 h1 => by have := d2 v h0 h1; omega
  · have d1 := compl_bound G e hmono i1 (hb1 ⟨1, i1⟩ (by simp only; omega)) (e ⟨1, i1⟩)
      (by rw [e.symm_apply_apply])
    refine twoHigh m r Gᶜ univ (e ⟨0, i0⟩) (e ⟨1, i1⟩) hne hW
      (by have := d0 (e ⟨0, i0⟩); simp only at this; omega) (by simp only at d1; omega)
      fun v _ h0 h1 => d2 v h0 h1

/-- **The conjecture for `m ≤ 3`, every `r`.** -/
theorem bkt_m_le_three (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (hm : 1 ≤ m) (hm3 : m ≤ 3) (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (hbkt : BKT G r m e) : HasCliqueFactor G r := by
  have hn : Fintype.card V = r * m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have h2m : 2 * m ≤ r * m := Nat.mul_le_mul_right _ hr
  by_cases h3 : m ≤ 2
  · refine bkt_two_deficient G r m hr hm e hmono hbkt fun i hi => ?_
    have hmi : m < r * m := by omega
    exact (hbkt.2 ⟨m, hmi⟩ rfl).trans (hmono (show (⟨m, hmi⟩ : Fin (r * m)) ≤ i by
      rw [Fin.le_def]; simp only; omega))
  obtain rfl : m = 3 := by omega
  obtain ⟨hb1, hb2⟩ := hbkt
  have i0 : 0 < r * 3 := by omega
  have i1 : 1 < r * 3 := by omega
  have i2 : 2 < r * 3 := by omega
  have i3 : 3 < r * 3 := by omega
  have ne : ∀ i j (hi : i < r * 3) (hj : j < r * 3), i ≠ j → e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ :=
    fun i j hi hj hij h => hij (Fin.mk.inj (e.injective h))
  have d0 := fun v => compl_bound G e hmono i0 (hb1 ⟨0, i0⟩ (by simp only; omega)) v (Nat.zero_le _)
  have d1 := fun v => compl_bound G e hmono i1 (hb1 ⟨1, i1⟩ (by simp only; omega)) v
  have d3 := fun v => compl_bound G e hmono i3 (hb2 ⟨3, i3⟩ rfl) v
  simp only at d0 d1
  refine factor_of_compl (threeHigh r Gᶜ univ (e ⟨0, i0⟩) (e ⟨1, i1⟩) (e ⟨2, i2⟩) (ne _ _ _ _ (by omega))
      (ne _ _ _ _ (by omega)) (ne _ _ _ _ (by omega)) (by rw [card_univ, hn])
      (by have := d0 (e ⟨0, i0⟩); omega)
      (by have := d1 (e ⟨1, i1⟩) (by rw [e.symm_apply_apply]); omega)
      (by have := d1 (e ⟨2, i2⟩) (by rw [e.symm_apply_apply]; simp only; omega); omega)
      fun v _ h0 h1 h2 => ?_)
  have := d3 v (by
    have := index_ne e i0 h0; have := index_ne e i1 h1; have := index_ne e i2 h2; omega)
  omega

end CliqueFactors
