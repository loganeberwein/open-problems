import ErdosSos

#check @ErdosSos.erdos_sos
#check @ErdosSos.erdos_sos_averageDegree
#check @ErdosSos.weighted_failure_bound
#check @ErdosSos.weighted_failure_bound_tree
#check @ErdosSos.non_jumping_bound

#print axioms ErdosSos.w_nonneg
#print axioms ErdosSos.w_zero
#print axioms ErdosSos.w_succ_succ
#print axioms ErdosSos.w_succ_left
#print axioms ErdosSos.w_step
#print axioms ErdosSos.ind_nonneg
#print axioms ErdosSos.ind_le_one
#print axioms ErdosSos.ind_anti
#print axioms ErdosSos.hit_nonneg
#print axioms ErdosSos.hit_anti
#print axioms ErdosSos.sum_insert_powerset
#print axioms ErdosSos.sum_split
#print axioms ErdosSos.sum_swap_out
#print axioms ErdosSos.sum_swap_in
#print axioms ErdosSos.hit_empty
#print axioms ErdosSos.hit_rec
#print axioms ErdosSos.hit_restrict
#print axioms ErdosSos.Glue.up
#print axioms ErdosSos.hit_glue
#print axioms ErdosSos.hit_le_del
#print axioms ErdosSos.sum_del_le
#print axioms ErdosSos.planting_A
#print axioms ErdosSos.planting_B
#print axioms ErdosSos.hit_inter
#print axioms ErdosSos.Plant.up
#print axioms ErdosSos.nbr_subset
#print axioms ErdosSos.Q_plant
#print axioms ErdosSos.RTree.hosts_up
#print axioms ErdosSos.RTree.root_mem
#print axioms ErdosSos.RTree.mem_of_edge
#print axioms ErdosSos.RTree.size_eq
#print axioms ErdosSos.RTree.Hosts.embed
#print axioms ErdosSos.RTree.exists_attach
#print axioms ErdosSos.RTree.exists_of_isTree
#print axioms ErdosSos.weighted_failure_bound
#print axioms ErdosSos.EmbedsAt.of_hosts
#print axioms ErdosSos.weighted_failure_bound_tree
#print axioms ErdosSos.EmbedsAt.up
#print axioms ErdosSos.non_jumping_bound
#print axioms ErdosSos.erdos_sos
#print axioms ErdosSos.erdos_sos_averageDegree

/-- The off-by-one version (average degree `> k - 2`, trees with `k` *edges*) is false: `K_k` has
average degree `k - 1` and contains no graph on `k + 1` vertices. -/
theorem ErdosSos.off_by_one_fails (k : ℕ) (T : SimpleGraph (Fin (k + 1))) :
    ¬ T.IsContained (⊤ : SimpleGraph (Fin k)) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

#print axioms ErdosSos.off_by_one_fails
