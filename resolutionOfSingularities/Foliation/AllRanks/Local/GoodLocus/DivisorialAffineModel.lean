import Foliation.AllRanks.Local.GoodLocus.MonomialValuationFromModel

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus Statement.CompleteModels

def ThetaStableAffineModelExists : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (μ : AddValuation L (WithTop ℤ)), IsDivisorial k μ →
    ∀ (S : Finset L), (∀ z ∈ S, 0 ≤ μ z) → ∀ θ : Derivation k L L, PreservesValuation μ θ →
    ∃ A2 : Subalgebra k L, A2.FG ∧ (∀ z ∈ S, z ∈ A2) ∧ (∀ a ∈ A2, 0 ≤ μ a) ∧ (∀ a ∈ A2, θ a ∈ A2) ∧
      (∀ z : L, ∃ a ∈ A2, ∃ b ∈ A2, b ≠ 0 ∧ z = a / b) ∧
      ∀ f : L, 0 ≤ μ f → ∃ a ∈ A2, ∃ b ∈ A2, μ b = 0 ∧ f = a / b

def valuationNonnegSubalgebra {k L : Type*} [Field k] [Field L] [Algebra k L] (μ : AddValuation L (WithTop ℤ))
    (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) : Subalgebra k L where
  carrier := {f | 0 ≤ μ f}
  mul_mem' := fun ha hb => by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *; exact add_nonneg ha hb
  add_mem' := fun ha hb => le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
  algebraMap_mem' := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · simp [htriv c hc]

theorem addValuation_map_prod {L : Type*} [Field L] (μ : AddValuation L (WithTop ℤ)) {κ : Type*} (s : Finset κ) (f : κ → L) :
    μ (∏ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]

theorem thetaStableAffineModelExists : ThetaStableAffineModelExists.{u} := by
  intro k L _ _ _ μ hdiv S hS θ hθ
  classical
  obtain ⟨htriv, -, A, hAfg, -, hAfrac, P, hP, -, hloc⟩ := hdiv
  have hmemO : ∀ f : L, 0 ≤ μ f ↔ f ∈ localizationSet k A P := fun f => by
    rw [← hloc]; exact Iff.rfl
  have h1P : (1 : A) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hAO : ∀ a : A, 0 ≤ μ (a : L) := fun a =>
    (hmemO _).2 ⟨a, 1, h1P, by simp⟩
  have hbP : ∀ b : A, b ∉ P → μ (b : L) = 0 := by
    intro b hb
    have hb0 : (b : L) ≠ 0 := by
      intro h0
      exact hb ((Subtype.ext h0 : b = 0) ▸ P.zero_mem)
    have h1 := hAO b
    have h2 := (hmemO ((b : L)⁻¹)).2 ⟨1, b, hb, by simp⟩
    rw [AddValuation.map_inv] at h2
    have hne : μ (b : L) ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hb0
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hz] at h1 h2 ⊢
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h2
    have a1 : (0 : ℤ) ≤ z := by exact_mod_cast h1
    have a2 : (0 : ℤ) ≤ -z := by exact_mod_cast h2
    have : z = 0 := by omega
    rw [this]; rfl
  obtain ⟨tA, htA⟩ := hAfg
  let T0 : Finset L := tA ∪ S
  have hT0O : ∀ t ∈ T0, 0 ≤ μ t := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · have : t ∈ A := by rw [← htA]; exact Algebra.subset_adjoin h
      exact hAO ⟨t, this⟩
    · exact hS t h
  have hθloc : ∀ t ∈ T0, ∃ a b : A, b ∉ P ∧ θ t = (a : L) / (b : L) := fun t ht =>
    (hmemO _).1 (le_trans (hT0O t ht) (hθ t))
  choose! a b hab using hθloc
  let g : L := ∏ t ∈ T0, (b t : L)
  have hbne : ∀ t ∈ T0, (b t : L) ≠ 0 := by
    intro t ht h0
    exact (hab t ht).1 ((Subtype.ext h0 : b t = 0) ▸ P.zero_mem)
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 hbne
  have hgμ : μ g = 0 := by
    simp only [g]
    rw [addValuation_map_prod]
    exact Finset.sum_eq_zero (fun t ht => hbP _ (hab t ht).1)
  let A2 : Subalgebra k L := Algebra.adjoin k ((T0 : Set L) ∪ {g⁻¹})
  have hA2fg : A2.FG := ⟨insert g⁻¹ T0, by
    show Algebra.adjoin k _ = Algebra.adjoin k _
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]⟩
  have hT0A2 : ∀ t ∈ T0, t ∈ A2 := fun t ht => Algebra.subset_adjoin (Or.inl ht)
  have hginv : g⁻¹ ∈ A2 := Algebra.subset_adjoin (Or.inr rfl)
  have hAA2 : A ≤ A2 := by
    rw [← htA, Algebra.adjoin_le_iff]
    intro t ht; exact hT0A2 t (Finset.mem_union_left _ ht)

  have hA2O : A2 ≤ valuationNonnegSubalgebra μ htriv := by
    rw [Algebra.adjoin_le_iff]
    rintro t (ht | ht)
    · exact hT0O t ht
    · rw [Set.mem_singleton_iff] at ht
      show 0 ≤ μ t
      rw [ht, AddValuation.map_inv, hgμ]; simp

  have hθT0 : ∀ t ∈ T0, θ t ∈ A2 := by
    intro t ht
    have hsplit : g = (b t : L) * ∏ t' ∈ T0.erase t, (b t' : L) := (Finset.mul_prod_erase T0 _ ht).symm
    have hpe : ∏ t' ∈ T0.erase t, (b t' : L) ∈ A2 :=
      Subalgebra.prod_mem _ (fun t' _ => hAA2 (b t').2)
    have : θ t = (a t : L) * (∏ t' ∈ T0.erase t, (b t' : L)) * g⁻¹ := by
      have hp0 : ∏ t' ∈ T0.erase t, (b t' : L) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsplit; exact hg0 hsplit
      rw [(hab t ht).2, hsplit]
      field_simp [hbne t ht, hp0]
    rw [this]
    exact mul_mem (mul_mem (hAA2 (a t).2) hpe) hginv
  let T : Subalgebra k L :=
    { carrier := {z | z ∈ A2 ∧ θ z ∈ A2}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c => ⟨Subalgebra.algebraMap_mem _ c, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩ }
  have hT0T : ∀ t ∈ T0, t ∈ T := fun t ht => ⟨hT0A2 t ht, hθT0 t ht⟩
  have hAT : A ≤ T := by
    rw [← htA, Algebra.adjoin_le_iff]
    intro t ht; exact hT0T t (Finset.mem_union_left _ ht)
  have hgA : g ∈ A := Subalgebra.prod_mem _ (fun t _ => (b t).2)
  have hgT : g⁻¹ ∈ T := by
    refine ⟨hginv, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hginv 2)) (hAT hgA).2
  have hA2T : A2 ≤ T := by
    rw [Algebra.adjoin_le_iff]
    rintro t (ht | ht)
    · exact hT0T t ht
    · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hgT
  refine ⟨A2, hA2fg, fun z hz => hT0A2 z (Finset.mem_union_right _ hz), fun z hz => hA2O hz,
    fun z hz => (hA2T hz).2, ?_, ?_⟩
  · intro z
    obtain ⟨a', ha', b', hb', hb0, rfl⟩ := hAfrac z
    exact ⟨a', hAA2 ha', b', hAA2 hb', hb0, rfl⟩
  · intro f hf
    obtain ⟨a', b', hb', rfl⟩ := (hmemO f).1 hf
    exact ⟨a', hAA2 a'.2, b', hAA2 b'.2, hbP b' hb', rfl⟩

end Foliation.AllRanks.Local.GoodLocus
