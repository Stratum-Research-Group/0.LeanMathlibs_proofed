import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra
namespace LocalHenselizationToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem valuation_symm_apply {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, w (g z) = w z) : ∀ z, w (g.symm z) = w z := fun z => by
  conv_rhs => rw [← g.apply_symm_apply z]
  rw [hg]

theorem HenselizationSubalgebra.zpow_mem {B : Subalgebra k Ω} (H : HenselizationSubalgebra w B) {u : Ω} (hu : u ∈ H.S) (h1 : w u = 1) (n : ℤ) :
    u ^ n ∈ H.S := by
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hu n
  · rw [zpow_negSucc]; exact H.inv _ (pow_mem hu _) (by rw [map_pow, h1, one_pow])

theorem map_laurentMonomial_div (g : Ω ≃ₐ[k] Ω) {r : ℕ} (x : Fin r → Ω) (b : Fin r → ℤ) :
    g (laurentMonomial x b) / laurentMonomial x b = ∏ i, (g (x i) / x i) ^ b i := by
  simp only [laurentMonomial, map_prod, map_zpow₀, div_zpow, Finset.prod_div_distrib]

theorem stableAt_of_henselizationSubalgebra (C : MonomialChart w K) (H : HenselizationSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z) (hga : ∀ i, g (a i) = a i)
    (h1 : ∀ f ∈ C.R, g f ∈ H.S) (h2 : ∀ f ∈ C.R, g.symm f ∈ H.S)
    (h3 : ∀ i, g (C.x i) / C.x i ∈ H.S) : StableAt C a g := by
  have hBg : ∀ (h : Ω ≃ₐ[k] Ω), (∀ i, h (a i) = a i) → (∀ f ∈ C.R, h f ∈ H.S) →
      ∀ f ∈ C.R ⊔ Algebra.adjoin k (Set.range a), h f ∈ H.S := by
    intro h ha hR f hf
    have : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ H.S.comap (h : Ω →ₐ[k] Ω) := by
      refine sup_le (fun z hz => hR z hz) (Algebra.adjoin_le ?_)
      rintro _ ⟨i, rfl⟩
      change h (a i) ∈ H.S; rw [ha]
      exact H.le_subalgebra ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact this hf
  have hsa : ∀ i, g.symm (a i) = a i := fun i => by
    conv_lhs => rw [← hga i]
    exact g.symm_apply_apply _
  refine ⟨Set.Subset.antisymm ?_ ?_, fun i => H.mem_subalgebra_iff.1 (h3 i)⟩
  · rintro _ ⟨f, hf, rfl⟩; exact H.map_mem_localHenselization g hg (hBg g hga h1) hf
  · intro f hf
    exact ⟨g.symm f, H.map_mem_localHenselization g.symm (valuation_symm_apply hg) (hBg g.symm hsa h2) hf, g.apply_symm_apply f⟩

theorem map_mem_of_isToricRefinement {C C'' : MonomialChart w K} (hT : IsToricRefinement C C'') (H : HenselizationSubalgebra w (C''.R ⊔ Algebra.adjoin k (Set.range a)))
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z) (h1 : ∀ f ∈ C.R, g f ∈ H.S)
    (h3 : ∀ i, g (C.x i) / C.x i ∈ H.S) :
    (∀ f ∈ C''.R, g f ∈ H.S) ∧ ∀ j, g (C''.x j) / C''.x j ∈ H.S := by
  have hR'' : ∀ f ∈ C''.R, f ∈ H.S := fun f hf =>
    H.le_subalgebra ((le_sup_left : C''.R ≤ _) hf)
  have hrat : ∀ j, g (C''.x j) / C''.x j ∈ H.S := by
    intro j
    obtain ⟨b, hb⟩ := hT.2.1 j
    rw [hb, map_laurentMonomial_div]
    refine prod_mem fun i _ => H.zpow_mem (h3 i) ?_ _
    rw [map_div₀, hg, div_self ((map_ne_zero w).2 (C.monomialCoordinates_ne_zero i))]
  refine ⟨fun f hf => ?_, hrat⟩
  rw [hT.2.2.2.2] at hf
  refine H.map_mem_of_mem_localizationAtCenter g hg (fun z hz => ?_) hf
  have : C.R ⊔ Algebra.adjoin k (Set.range C''.x) ≤ H.S.comap (g : Ω →ₐ[k] Ω) := by
    refine sup_le (fun z hz => h1 z hz) (Algebra.adjoin_le ?_)
    rintro _ ⟨j, rfl⟩
    change g (C''.x j) ∈ H.S
    have hx : C''.x j ≠ 0 := C''.monomialCoordinates_ne_zero j
    rw [show g (C''.x j) = g (C''.x j) / C''.x j * C''.x j by field_simp]
    exact mul_mem (hrat j) (hR'' _ (C''.x_mem j).1)
  exact this hz

theorem stableAt_of_eq_or_isToricRefinement (hPC : ∀ C'' : MonomialChart w K, Nonempty (HenselizationSubalgebra w (C''.R ⊔ Algebra.adjoin k (Set.range a))))
    (C' : MonomialChart w K) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z) (hga : ∀ i, g (a i) = a i)
    (h1 : ∀ f ∈ C'.R, g f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a)))
    (h2 : ∀ f ∈ C'.R, g.symm f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a)))
    (h3 : ∀ i, g (C'.x i) / C'.x i ∈ localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a)))
    (h4 : ∀ i, g.symm (C'.x i) / C'.x i ∈ localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a))) :
    ∀ C'' : MonomialChart w K, (C'' = C' ∨ IsToricRefinement C' C'') → StableAt C'' a g := by
  rintro C'' (rfl | hT)
  · obtain ⟨H⟩ := hPC C''
    exact stableAt_of_henselizationSubalgebra C'' H g hg hga (fun f hf => H.mem_subalgebra_iff.2 (h1 f hf)) (fun f hf => H.mem_subalgebra_iff.2 (h2 f hf))
      (fun i => H.mem_subalgebra_iff.2 (h3 i))
  · obtain ⟨H⟩ := hPC C''
    have hsub : localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a)) ⊆ (H.S : Set Ω) := by
      rw [H.coe]; exact localHenselization_mono (sup_le_sup_right hT.1.localRing_le _)
    obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hT H g hg (fun f hf => hsub (h1 f hf)) (fun i => hsub (h3 i))
    obtain ⟨hB, -⟩ := map_mem_of_isToricRefinement hT H g.symm (valuation_symm_apply hg) (fun f hf => hsub (h2 f hf)) (fun i => hsub (h4 i))
    exact stableAt_of_henselizationSubalgebra C'' H g hg hga hA hB hA'

end LocalHenselizationToricRefinement
end Desingularization.SemistableReduction.FormalFlows
