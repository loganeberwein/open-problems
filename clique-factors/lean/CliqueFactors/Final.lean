import CliqueFactors.Core
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring

/-!
# The final statements: Hajnal–Szemerédi, Theorem A and Theorem B
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- `G` has a `K_k`-factor: disjoint `k`-cliques covering all vertices -/
def HasCliqueFactor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Finset (Finset V), (∀ s ∈ P, G.IsNClique k s) ∧
    (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = univ

/-- `F` has an equitable `m`-colouring with all classes of size `k` -/
def HasEquitable (F : SimpleGraph V) (m k : ℕ) : Prop :=
  ∃ C : F.Coloring (Fin m), ∀ i, (univ.filter fun v => C v = i).card = k

theorem hasEquitable_of_equit {F : SimpleGraph V} {m k : ℕ} {c : V → ℕ}
    (h : Equit F univ m k c) : HasEquitable F m k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, h1 v (mem_univ _)⟩) ?_, fun i => ?_⟩
  · intro a b hab e
    exact h2 a (mem_univ _) b (mem_univ _) hab (Fin.mk.inj e)
  · rw [← h3 i i.isLt]
    refine congrArg card (ext fun v => ?_)
    rw [mem_cls, mem_filter]
    exact and_congr_right fun _ => ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩

theorem factor_of_hasEquitable {G : SimpleGraph V} {m k : ℕ} (h : HasEquitable Gᶜ m k) :
    HasCliqueFactor G k := by
  obtain ⟨C, hC⟩ := h
  refine ⟨univ.image fun i : Fin m => univ.filter fun v => C v = i, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.1 hs
    refine ⟨fun a ha b hb hab => ?_, hC i⟩
    by_contra hn
    exact C.valid ((SimpleGraph.compl_adj G a b).2 ⟨hab, hn⟩)
      ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  · intro s hs t ht hst
    obtain ⟨i, _, rfl⟩ := mem_image.1 (mem_coe.1 hs)
    obtain ⟨j, _, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    refine disjoint_left.2 fun v hv hw => hst ?_
    rw [← (mem_filter.1 hv).2, ← (mem_filter.1 hw).2]
  · refine eq_univ_of_forall fun v => mem_biUnion.2 ⟨_, mem_image.2 ⟨C v, mem_univ _, rfl⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, rfl⟩

theorem deg_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : deg G univ v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  unfold deg
  refine congrArg card (ext fun u => ?_)
  simp

theorem deg_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg Gᶜ univ v + G.degree v + 1 = Fintype.card V := by
  have h := G.degree_compl v
  have h' : deg Gᶜ univ v = Fintype.card V - 1 - G.degree v := by
    rw [← h, ← deg_univ]
  have h2 := G.degree_lt_card_verts v
  omega

/-- **Hajnal–Szemerédi**, complement form: an equitable colouring of the complement -/
theorem hajnal_szemeredi_complement (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hn : Fintype.card V = k * m) (hdeg : ∀ v, (k - 1) * m ≤ G.degree v) :
    HasEquitable Gᶜ m k := by
  have h : ∀ v ∈ (univ : Finset V), deg Gᶜ univ v + 1 ≤ m := by
    intro v _
    have h1 := deg_compl G v
    have h2 := hdeg v
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, Nat.zero_mul] at hn; omega
      · exact h0
    have h3 : k * m = (k - 1) * m + m := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.add_one_mul]
    omega
  obtain ⟨c, hc⟩ := hs_all V m Gᶜ univ k (by rw [card_univ, hn]) h
  exact hasEquitable_of_equit hc

/-- **Hajnal–Szemerédi**, clique factor form -/
theorem hajnal_szemeredi_cliqueFactor (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hn : Fintype.card V = k * m) (hdeg : ∀ v, (k - 1) * m ≤ G.degree v) :
    HasCliqueFactor G k :=
  factor_of_hasEquitable (hajnal_szemeredi_complement G k m hn hdeg)

/-- **Hajnal–Szemerédi**, equitable colouring form, for any number of vertices -/
theorem hajnal_szemeredi_equitable (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hdeg : ∀ v, G.degree v ≤ r) :
    ∃ C : G.Coloring (Fin (r + 1)), ∀ i j,
      (univ.filter fun v => C v = i).card ≤ (univ.filter fun v => C v = j).card + 1 := by
  set n := Fintype.card V with hn
  set k := (n + r) / (r + 1) with hk
  set p := k * (r + 1) - n with hp
  have hdm := Nat.div_add_mod (n + r) (r + 1)
  have hmod := Nat.mod_lt (n + r) (Nat.succ_pos r)
  rw [← hk, mul_comm] at hdm
  simp only [Nat.succ_eq_add_one] at hmod
  have hpr : p ≤ r := by omega
  have hnp : n + p = k * (r + 1) := by omega
  -- pad with a clique on `p` new vertices
  let H : SimpleGraph (V ⊕ Fin p) :=
    { Adj := fun a b => match a, b with
        | .inl a, .inl b => G.Adj a b
        | .inr a, .inr b => a ≠ b
        | _, _ => False
      symm := by
        constructor
        rintro (a | a) (b | b) h
        exacts [G.adj_symm h, h.elim, h.elim, Ne.symm h]
      loopless := by
        constructor
        rintro (a | a) h
        exacts [G.irrefl h, h rfl] }
  have hH : ∀ v ∈ (univ : Finset (V ⊕ Fin p)), deg H univ v + 1 ≤ r + 1 := by
    rintro (a | a) _
    · have : deg H univ (.inl a) ≤ G.degree a := by
        have hsub : univ.filter (H.Adj (.inl a))
            ⊆ (univ.filter (G.Adj a)).image Sum.inl := by
          rintro (b | b) hb
          · exact mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2⟩, rfl⟩
          · exact (mem_filter.1 hb).2.elim
        rw [← deg_univ]
        unfold deg
        convert (card_le_card hsub).trans card_image_le
      have := hdeg a
      omega
    · have : deg H univ (.inr a) ≤ p - 1 := by
        have hsub : univ.filter (H.Adj (.inr a)) ⊆ (univ.erase a).image Sum.inr := by
          rintro (b | b) hb
          · exact (mem_filter.1 hb).2.elim
          · exact mem_image.2 ⟨b, mem_erase.2 ⟨Ne.symm (mem_filter.1 hb).2, mem_univ _⟩, rfl⟩
        refine (card_le_card hsub).trans (card_image_le.trans ?_)
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have := a.isLt
      omega
  obtain ⟨c, h1, h2, h3⟩ := hs_all (V ⊕ Fin p) (r + 1) H univ k
    (by rw [card_univ, Fintype.card_sum, Fintype.card_fin, ← hn, hnp]) hH
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c (.inl v), h1 _ (mem_univ _)⟩) ?_, ?_⟩
  · intro a b hab e
    exact h2 (.inl a) (mem_univ _) (.inl b) (mem_univ _) hab (Fin.mk.inj e)
  -- each class has size `k` or `k - 1`
  have bounds : ∀ i : Fin (r + 1),
      (univ.filter fun v : V => c (.inl v) = i.val).card ≤ k ∧
      k ≤ (univ.filter fun v : V => c (.inl v) = i.val).card + 1 := by
    intro i
    set X := univ.filter fun v : V => c (.inl v) = i.val with hX
    set Y := univ.filter fun v : Fin p => c (.inr v) = i.val with hY
    have hsplit : cls univ c i.val = X.image Sum.inl ∪ Y.image Sum.inr := by
      ext (v | v)
      · simp [mem_cls, hX, hY]
      · simp [mem_cls, hX, hY]
    have hd : Disjoint (X.image Sum.inl) (Y.image (Sum.inr : Fin p → V ⊕ Fin p)) := by
      refine disjoint_left.2 fun v hv hw => ?_
      obtain ⟨a, _, rfl⟩ := mem_image.1 hv
      obtain ⟨b, _, h⟩ := mem_image.1 hw
      cases h
    have hsum : X.card + Y.card = k := by
      rw [← h3 i.val i.isLt, hsplit, card_union_of_disjoint hd,
        card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective]
    have hY1 : Y.card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => by_contra fun hab => ?_
      exact h2 (.inr a) (mem_univ _) (.inr b) (mem_univ _) hab
        ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    omega
  intro i j
  have e : ∀ l : Fin (r + 1), (univ.filter fun v : V =>
      (⟨c (.inl v), h1 _ (mem_univ _)⟩ : Fin (r + 1)) = l)
      = univ.filter fun v : V => c (.inl v) = l.val := fun l =>
    filter_congr fun v _ => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  change (univ.filter fun v : V => (⟨c (.inl v), h1 _ (mem_univ _)⟩ : Fin (r + 1)) = i).card
    ≤ (univ.filter fun v : V => (⟨c (.inl v), h1 _ (mem_univ _)⟩ : Fin (r + 1)) = j).card + 1
  rw [e i, e j]
  have := (bounds i).1
  have := (bounds j).2
  omega

/-- **Theorem A**, for classes of size `k` (`k = 4` is the stated case) -/
theorem theorem_A (F : SimpleGraph V) [DecidableRel F.Adj] (k m : ℕ) (S : Finset V) (x : V)
    (hn : Fintype.card V = k * m) (hS : S.card + 1 = k)
    (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) (hx : x ∉ S)
    (hrest : ∃ c : V → ℕ, (∀ v ∉ insert x S, c v < m - 1) ∧
      (∀ u ∉ insert x S, ∀ v ∉ insert x S, F.Adj u v → c u ≠ c v) ∧
      ∀ i < m - 1, (univ.filter fun v => v ∉ insert x S ∧ c v = i).card = k)
    (hdeg : ∀ v ∉ S, F.degree v + 1 ≤ m)
    (hsum : ∑ s ∈ S, F.degree s ≤ k * (m - 1)) :
    HasEquitable F m k := by
  obtain ⟨d, h1, h2, h3⟩ := hrest
  have mem : ∀ v, v ∈ univ \ insert x S ↔ v ∉ insert x S := fun v => by
    rw [mem_sdiff]; exact and_iff_right (mem_univ _)
  obtain ⟨c, hc⟩ := core m (fun q _ => hs_all V q) F univ k S x (by rw [card_univ, hn])
    (subset_univ _) hS hSind (mem_univ _) hx
    ⟨d, fun v hv => h1 v ((mem v).1 hv),
      fun u hu v hv huv => h2 u ((mem u).1 hu) v ((mem v).1 hv) huv, fun i hi => by
        rw [← h3 i hi]
        refine congrArg card (ext fun v => ?_)
        rw [mem_cls, mem, mem_filter]
        exact (and_iff_right (mem_univ v)).symm⟩
    (fun v _ hv => by rw [deg_univ]; exact hdeg v hv)
    (by simpa only [deg_univ] using hsum)
  exact hasEquitable_of_equit hc

/-- Theorem B for the complement graph `F`: one vertex of degree at most `2m − 2`, all others at
most `m − 1` -/
theorem theorem_B_aux (r m : ℕ) (hr : 2 ≤ r) (F : SimpleGraph V) (v : V)
    (hn : Fintype.card V = r * m) (hv : deg F univ v + 2 ≤ 2 * m)
    (hdeg : ∀ u, u ≠ v → deg F univ u + 1 ≤ m) : ∃ c, Equit F univ m r c := by
  have hW : (univ : Finset V).card = r * m := by rw [card_univ, hn]
  induction h : ∑ u, deg F univ u using Nat.strong_induction_on generalizing F with
  | _ e ih =>
    by_cases hsmall : deg F univ v + 1 ≤ m
    · refine hs_all V m F univ r hW fun u _ => ?_
      by_cases hu : u = v
      · rw [hu]; exact hsmall
      · exact hdeg u hu
    have hm1 : 1 ≤ m := by omega
    obtain ⟨x, hx⟩ : (univ.filter (F.Adj v)).Nonempty := by
      rw [← card_pos]
      change 0 < deg F univ v
      omega
    have hvx : F.Adj v x := (mem_filter.1 hx).2
    obtain ⟨F', hF'⟩ : ∃ F' : SimpleGraph V, F' = F.deleteEdges {s(v, x)} := ⟨_, rfl⟩
    have adj' : ∀ a b, F.Adj a b → ¬ (s(a, b) = s(v, x)) → F'.Adj a b := fun a b h1 h2 => by
      rw [hF', SimpleGraph.deleteEdges_adj]; exact ⟨h1, h2⟩
    have sub : ∀ u, univ.filter (F'.Adj u) ⊆ univ.filter (F.Adj u) := fun u w hw => by
      have h2 := (mem_filter.1 hw).2
      rw [hF', SimpleGraph.deleteEdges_adj] at h2
      exact mem_filter.2 ⟨mem_univ _, h2.1⟩
    have le : ∀ u, deg F' univ u ≤ deg F univ u := fun u => card_le_card (sub u)
    have lt : ∑ u, deg F' univ u < e := by
      rw [← h]
      refine sum_lt_sum (fun u _ => le u) ⟨v, mem_univ _, card_lt_card ⟨sub v, fun hs => ?_⟩⟩
      have := (mem_filter.1 (hs hx)).2
      rw [hF', SimpleGraph.deleteEdges_adj] at this
      exact this.2 rfl
    obtain ⟨c, hcm, hcp, hck⟩ := ih _ lt F' (by have := le v; omega)
      (fun u hu => by have := le u; have := hdeg u hu; omega) rfl
    by_cases hcol : c v = c x
    swap
    · refine ⟨c, hcm, fun a ha b hb hab heq => ?_, hck⟩
      by_cases hs : s(a, b) = s(v, x)
      · rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at heq; exact hcol heq
        · rw [h1, h2] at heq; exact hcol heq.symm
      · exact hcp a ha b hb (adj' a b hab hs) heq
    set i0 := c v with hi0
    have hi0m : i0 < m := hcm v (mem_univ _)
    set S := (cls univ c i0).erase x with hS
    have hxcls : x ∈ cls univ c i0 := mem_cls.2 ⟨mem_univ _, hcol.symm⟩
    have hSk : S.card + 1 = r := by rw [hS, card_erase_add_one hxcls, hck i0 hi0m]
    have hins : insert x S = cls univ c i0 := insert_erase hxcls
    have hvS : v ∈ S := mem_erase.2 ⟨hvx.ne, mem_cls.2 ⟨mem_univ _, rfl⟩⟩
    have hrest : ∃ d, Equit F (univ \ insert x S) (m - 1) r d := by
      rw [hins]
      set d : V → ℕ := fun u => if c u < i0 then c u else c u - 1 with hd
      have memR : ∀ u, u ∈ univ \ cls univ c i0 ↔ c u ≠ i0 := fun u => by
        rw [mem_sdiff, mem_cls]
        exact ⟨fun h e => h.2 ⟨mem_univ _, e⟩, fun h => ⟨mem_univ _, fun e => h e.2⟩⟩
      refine ⟨d, fun u hu => ?_, fun a ha b hb hab heq => ?_, fun i hi => ?_⟩
      · have h2 := (memR u).1 hu
        have := hcm u (mem_univ _)
        simp only [hd]
        split <;> omega
      · have ha0 := (memR a).1 ha
        have hb0 := (memR b).1 hb
        have hne : c a ≠ c b := by
          refine hcp a (mem_univ _) b (mem_univ _) (adj' a b hab fun hs => ?_)
          rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ha0 (by rw [h1])
          · exact ha0 (by rw [h1, ← hcol])
        simp only [hd] at heq
        split at heq <;> split at heq <;> omega
      · have : cls (univ \ cls univ c i0) d i = cls univ c (if i < i0 then i else i + 1) := by
          ext u
          rw [mem_cls, mem_cls, memR]
          simp only [hd, mem_univ, true_and]
          constructor
          · rintro ⟨h2, h3⟩
            split at h3 <;> split <;> omega
          · intro h2
            split at h2
            · exact ⟨by omega, by rw [if_pos (by omega)]; exact h2⟩
            · exact ⟨by omega, by rw [if_neg (by omega)]; omega⟩
        rw [this]
        exact hck _ (by split <;> omega)
    refine core m (fun q _ => hs_all V q) F univ r S x hW (subset_univ _) hSk ?_ (mem_univ _)
      (fun h => (mem_erase.1 h).1 rfl) hrest
      (fun u _ hu => hdeg u (fun e => hu (e ▸ hvS))) ?_
    · intro a ha b hb hab
      obtain ⟨hax, ha'⟩ := mem_erase.1 ha
      obtain ⟨hbx, hb'⟩ := mem_erase.1 hb
      obtain ⟨_, hca⟩ := mem_cls.1 ha'
      obtain ⟨_, hcb⟩ := mem_cls.1 hb'
      refine hcp a (mem_univ _) b (mem_univ _) (adj' a b hab fun hs => ?_) (hca.trans hcb.symm)
      rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbx h2
      · exact hax h1
    · have h1 : ∑ s ∈ S.erase v, deg F univ s ≤ (S.erase v).card * (m - 1) := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun s hs => ?_
        have := hdeg s (mem_erase.1 hs).1
        omega
      have h2 : (S.erase v).card + 2 = r := by
        have := card_erase_add_one hvS
        omega
      have h3 : r * (m - 1) = (S.erase v).card * (m - 1) + 2 * (m - 1) := by
        conv_lhs => rw [← h2]
        rw [Nat.add_mul]
      rw [← add_sum_erase S _ hvS]
      omega

/-- **Theorem B**: `e` lists the vertices in order of non-decreasing degree, `d₁ ≥ (r−2)m + 1`
and `d₂ ≥ (r−1)m` -/
theorem theorem_B (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (h0 : ∀ i : Fin (r * m), i.val = 0 → (r - 2) * m + 1 ≤ G.degree (e i))
    (h1 : ∀ i : Fin (r * m), i.val = 1 → (r - 1) * m ≤ G.degree (e i)) :
    HasCliqueFactor G r := by
  have hn : Fintype.card V = r * m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have h2n : 2 ≤ r * m := le_trans (by omega) (Nat.mul_le_mul hr hm)
  have a1 : r * m = (r - 2) * m + 2 * m := by
    conv_lhs => rw [show r = (r - 2) + 2 by omega]
    rw [Nat.add_mul]
  have a2 : r * m = (r - 1) * m + m := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Nat.add_one_mul]
  set z : Fin (r * m) := ⟨0, by omega⟩ with hz
  obtain ⟨c, hc⟩ := theorem_B_aux r m hr Gᶜ (e z) hn
    (by have := deg_compl G (e z); have := h0 z rfl; omega)
    (fun u hu => by
      have hi : 1 ≤ (e.symm u).val := by
        rcases Nat.eq_zero_or_pos (e.symm u).val with h | h
        · refine absurd ?_ hu
          rw [show z = e.symm u from Fin.ext h.symm, e.apply_symm_apply]
        · exact h
      have hle : G.degree (e ⟨1, by omega⟩) ≤ G.degree (e (e.symm u)) := hmono hi
      rw [e.apply_symm_apply] at hle
      have := h1 ⟨1, by omega⟩ rfl
      have := deg_compl G u
      omega)
  exact factor_of_hasEquitable (hasEquitable_of_equit hc)

end CliqueFactors
