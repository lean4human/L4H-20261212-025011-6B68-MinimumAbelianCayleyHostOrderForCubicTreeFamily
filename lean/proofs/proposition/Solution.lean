import Target

private lemma treeFamilyBlockAdj_irrefl (a : Fin 5) : ¬ TreeFamilyBlockAdj a a := by
  intro h
  rcases h with ⟨_, _, hne, _⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact hne rfl
  · omega
  · omega
  · omega
  · omega

private lemma treeFamilyBlockAdj_symm {a b : Fin 5} (h : TreeFamilyBlockAdj a b) :
    TreeFamilyBlockAdj b a := by
  rcases h with ⟨ha, hb, hne, hnot⟩ | h | h
  · left
    refine ⟨hb, ha, hne.symm, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnot (Or.inr ⟨rfl, rfl⟩)
    · exact hnot (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma treeFamilyAdj_irrefl {p : ℕ} (T : SimpleGraph (Fin p))
    (u : TreeFamilyVertex T) : ¬ TreeFamilyAdj T u u := by
  cases u with
  | inl x => exact T.loopless.irrefl x
  | inr a => exact fun h => treeFamilyBlockAdj_irrefl a.2 h.2

private lemma treeFamilyAdj_symm {p : ℕ} (T : SimpleGraph (Fin p))
    {u v : TreeFamilyVertex T} (h : TreeFamilyAdj T u v) : TreeFamilyAdj T v u := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact T.symm.symm _ _ h
    | inr b => exact ⟨h.1.symm, h.2⟩
  | inr a =>
    cases v with
    | inl y => exact ⟨h.1.symm, h.2⟩
    | inr b => exact ⟨h.1.symm, treeFamilyBlockAdj_symm h.2⟩

private lemma exists_treeFamilyHasHostOrder {p : ℕ} (T : SimpleGraph (Fin p)) :
    ∃ N : ℕ, TreeFamilyHasHostOrder T N := by
  classical
  let labelFn : TreeFamilyVertex T → (TreeFamilyVertex T → ZMod 3) :=
    fun v => Pi.single v (1 : ZMod 3)
  have hInj : Function.Injective labelFn := by
    intro u v huv
    by_contra hne
    have h0 := congrArg (fun f => f u) huv
    simp [labelFn, hne] at h0
  let label : TreeFamilyVertex T ↪ (TreeFamilyVertex T → ZMod 3) := ⟨labelFn, hInj⟩
  let S : Set (TreeFamilyVertex T → ZMod 3) :=
    {g | ∃ u v : TreeFamilyVertex T, TreeFamilyAdj T u v ∧ g = label u - label v}
  refine ⟨Nat.card (TreeFamilyVertex T → ZMod 3), TreeFamilyVertex T → ZMod 3,
    inferInstance, inferInstance, rfl, S, label, ?_, ?_, ?_⟩
  · rintro ⟨u, v, huv, h0⟩
    have heq : label u = label v := sub_eq_zero.mp h0.symm
    exact treeFamilyAdj_irrefl T u (label.injective heq ▸ huv)
  · intro s
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨v, u, treeFamilyAdj_symm T huv, by abel⟩
    · rintro ⟨u, v, huv, hneg⟩
      refine ⟨v, u, treeFamilyAdj_symm T huv, ?_⟩
      have hs : s = -(-s) := (neg_neg s).symm
      rw [hs, hneg]
      abel
  · intro u v
    constructor
    · intro huv
      exact ⟨u, v, huv, rfl⟩
    · rintro ⟨u', v', huv', heq⟩
      have hu'v' : u' ≠ v' := fun h => treeFamilyAdj_irrefl T u' (h ▸ huv')
      have hu : u = u' := by
        by_contra hne
        have hval : label u u' - label v u' = label u' u' - label v' u' :=
          congrArg (fun f => f u') heq
        by_cases hvu' : v = u'
        · subst hvu'
          simp only [label, labelFn, Function.Embedding.coeFn_mk,
            Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne),
            Pi.single_eq_of_ne hu'v'] at hval
          exact absurd hval (by decide)
        · simp only [label, labelFn, Function.Embedding.coeFn_mk,
            Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne),
            Pi.single_eq_of_ne (Ne.symm hvu'), Pi.single_eq_of_ne hu'v'] at hval
          exact absurd hval (by decide)
      have hv : v = v' := by
        subst hu
        exact label.injective (sub_right_inj.mp heq)
      subst hu
      subst hv
      exact huv'

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨fun p T => Nat.find (exists_treeFamilyHasHostOrder T), ?_⟩
  intro p T _ _ _
  exact ⟨Nat.find_spec (exists_treeFamilyHasHostOrder T),
    fun N hN => Nat.find_min' (exists_treeFamilyHasHostOrder T) hN⟩
