import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilityUnderIsometries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_symm_apply_of_norm_apply {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
  rw [← hg (g.symm z), AlgEquiv.apply_symm_apply]

theorem norm_trans_apply_of_norm_apply {g g' : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖) :
    ∀ z, ‖(g.trans g') z‖ = ‖z‖ := fun z => by rw [AlgEquiv.trans_apply, hg', hg]

variable {κg : Subfield Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isStableAt_trans {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg (C.R ⊔ Algebra.adjoin k (Set.range a))) {g₁ g₂ : Ω ≃ₐ[k] Ω}
    (h₁ : IsStableAt κg C a g₁) (h₂ : IsStableAt κg C a g₂) : IsStableAt κg C a (g₂.trans g₁) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [AlgEquiv.coe_trans, Set.image_comp, h₂.1, h₁.1]
  · have e : (g₂.trans g₁) (C.x i) / C.x i = g₁ (g₂ (C.x i) / C.x i) * (g₁ (C.x i) / C.x i) := by
      rw [AlgEquiv.trans_apply, map_div₀]
      by_cases hx : C.x i = 0
      · simp [hx]
      · have h1 : g₁ (C.x i) ≠ 0 := by
          intro h; exact hx ((map_eq_zero_iff g₁ g₁.injective).1 h)
        field_simp
    rw [e]
    have m1 : g₁ (g₂ (C.x i) / C.x i) ∈ localHenselization κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
      rw [← h₁.1]; exact Set.mem_image_of_mem _ (h₂.2 i)
    exact H.mem_henselizationSubalgebra_iff.1 (mul_mem (H.mem_henselizationSubalgebra_iff.2 m1) (H.mem_henselizationSubalgebra_iff.2 (h₁.2 i)))

theorem image_localHenselization_eq {B : Subalgebra k Ω} (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg B) {σ : Ω ≃ₐ[k] Ω} (hσ : ∀ z, ‖σ z‖ = ‖z‖)
    (hκ : ∀ c ∈ κg, σ c = c) (h1 : ∀ f ∈ B, σ f ∈ B) (h2 : ∀ f ∈ B, σ.symm f ∈ B) :
    σ '' localHenselization κg (normValuation Ω) B = localHenselization κg (normValuation Ω) B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact H.map_mem_localHenselization σ hσ ⟨0, one_pos, fun c hc => by simp [hκ c hc]⟩ (fun f hf => H.le_henselizationSubalgebra (h1 f hf)) hy
  · intro y hy
    refine ⟨σ.symm y, H.map_mem_localHenselization σ.symm (norm_symm_apply_of_norm_apply hσ) ⟨0, one_pos, fun c hc => ?_⟩ (fun f hf => H.le_henselizationSubalgebra (h2 f hf)) hy, ?_⟩
    · have : σ.symm c = c := by rw [AlgEquiv.symm_apply_eq]; exact (hκ c hc).symm
      simp [this]
    · exact AlgEquiv.apply_symm_apply σ y

theorem isStableAt_conj {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg (C.R ⊔ Algebra.adjoin k (Set.range a))) {σ : Ω ≃ₐ[k] Ω}
    (hσ : ∀ z, ‖σ z‖ = ‖z‖) (hR : ∀ f ∈ C.R, σ f = f) (hκ : ∀ c ∈ κg, σ c = c) (e : Fin N ≃ Fin N) (ha : ∀ i, σ (a i) = a (e i))
    {g : Ω ≃ₐ[k] Ω} (hg : IsStableAt κg C a g) : IsStableAt κg C a (σ.symm.trans (g.trans σ)) := by
  set B := C.R ⊔ Algebra.adjoin k (Set.range a) with hB
  have hRs : ∀ f ∈ C.R, σ.symm f = f := fun f hf => by
    rw [AlgEquiv.symm_apply_eq]; exact (hR f hf).symm
  have has : ∀ i, σ.symm (a i) = a (e.symm i) := fun i => by
    rw [AlgEquiv.symm_apply_eq, ha, Equiv.apply_symm_apply]
  have hmap : ∀ τ : Ω ≃ₐ[k] Ω, (∀ f ∈ C.R, τ f = f) → (∀ i, ∃ j, τ (a i) = a j) → ∀ f ∈ B, τ f ∈ B := by
    intro τ hτR hτa
    have : B ≤ B.comap (τ : Ω →ₐ[k] Ω) := by
      refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
      · change τ f ∈ B; rw [hτR f hf]; exact (le_sup_left : C.R ≤ B) hf
      · rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hτa i
        change τ (a i) ∈ B; rw [hj]
        exact (le_sup_right : Algebra.adjoin k (Set.range a) ≤ B) (Algebra.subset_adjoin ⟨j, rfl⟩)
    exact fun f hf => this hf
  have hI : σ '' localHenselization κg (normValuation Ω) B = localHenselization κg (normValuation Ω) B :=
    image_localHenselization_eq H hσ hκ (hmap σ hR fun i => ⟨e i, ha i⟩)
      (fun f hf => by
        have := hmap σ.symm hRs (fun i => ⟨e.symm i, has i⟩) f hf
        exact this)
  have hIs : σ.symm '' localHenselization κg (normValuation Ω) B = localHenselization κg (normValuation Ω) B := by
    conv_lhs => rw [← hI]
    rw [← Set.image_comp]
    have : (⇑σ.symm ∘ ⇑σ) = id := by funext z; simp
    rw [this, Set.image_id]
  refine ⟨?_, fun i => ?_⟩
  · rw [AlgEquiv.coe_trans, AlgEquiv.coe_trans, Set.image_comp, Set.image_comp, hIs, hg.1, hI]
  · have hx : σ.symm (C.x i) = C.x i := hRs _ (C.x_mem i).1
    have hx' : σ (C.x i) = C.x i := hR _ (C.x_mem i).1
    have e1 : (σ.symm.trans (g.trans σ)) (C.x i) / C.x i = σ (g (C.x i) / C.x i) := by
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hx, map_div₀, hx']
    rw [e1, ← hI]
    exact Set.mem_image_of_mem _ (hg.2 i)

end StabilityUnderIsometries
end Desingularization.LogResolution.PushedBall
