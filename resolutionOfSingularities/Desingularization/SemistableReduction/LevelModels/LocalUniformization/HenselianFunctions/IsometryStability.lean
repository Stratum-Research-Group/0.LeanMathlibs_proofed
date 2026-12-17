import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebraMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRoots
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AppendedGaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ValuationRingToField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply_eq_of_isometry {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) : ∀ z, normValuation Ω (g z) = normValuation Ω z := fun z => by
  change ‖g z‖₊ = ‖z‖₊
  exact Subtype.ext (hg z)

theorem norm_symm_apply_eq {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
  rw [← hg (g.symm z), AlgEquiv.apply_symm_apply]

theorem norm_trans_apply_eq {g g' : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖) :
    ∀ z, ‖(g.trans g') z‖ = ‖z‖ := fun z => by rw [AlgEquiv.trans_apply, hg', hg]

theorem isStableUnder_trans {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : HenselizationSubalgebra.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) {g₁ g₂ : Ω ≃ₐ[k] Ω}
    (h₁ : IsStableUnder C a g₁) (h₂ : IsStableUnder C a g₂) : IsStableUnder C a (g₂.trans g₁) := by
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
    have m1 : g₁ (g₂ (C.x i) / C.x i) ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
      rw [← h₁.1]; exact Set.mem_image_of_mem _ (h₂.2 i)
    exact H.mem_iff.1 (mul_mem (H.mem_iff.2 m1) (H.mem_iff.2 (h₁.2 i)))

theorem image_localHenselization_of_isometry {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (H : HenselizationSubalgebra.HenselizationSubalgebra (normValuation Ω) B) {σ : Ω ≃ₐ[k] Ω} (hσ : ∀ z, ‖σ z‖ = ‖z‖)
    (h1 : ∀ f ∈ B, σ f ∈ B) (h2 : ∀ f ∈ B, σ.symm f ∈ B) : σ '' localHenselization (normValuation Ω) B = localHenselization (normValuation Ω) B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact H.map_mem_localHenselization σ (normValuation_apply_eq_of_isometry hσ) (fun f hf => H.le (h1 f hf)) hy
  · intro y hy
    refine ⟨σ.symm y, H.map_mem_localHenselization σ.symm (normValuation_apply_eq_of_isometry (norm_symm_apply_eq hσ)) (fun f hf => H.le (h2 f hf)) hy, ?_⟩
    exact AlgEquiv.apply_symm_apply σ y

theorem isStableUnder_conj {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : HenselizationSubalgebra.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) {σ : Ω ≃ₐ[k] Ω}
    (hσ : ∀ z, ‖σ z‖ = ‖z‖) (hR : ∀ f ∈ C.R, σ f = f) (e : Fin N ≃ Fin N) (ha : ∀ i, σ (a i) = a (e i))
    {g : Ω ≃ₐ[k] Ω} (hg : IsStableUnder C a g) : IsStableUnder C a (σ.symm.trans (g.trans σ)) := by
  set B := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) with hB
  have hRs : ∀ f ∈ C.R, σ.symm f = f := fun f hf => by
    rw [AlgEquiv.symm_apply_eq]; exact (hR f hf).symm
  have has : ∀ i, σ.symm (a i) = a (e.symm i) := fun i => by
    rw [AlgEquiv.symm_apply_eq, ha, Equiv.apply_symm_apply]
  have hmap : ∀ τ : Ω ≃ₐ[k] Ω, (∀ f ∈ C.R, τ f = f) → (∀ i, ∃ j, τ (a i) = a j) → ∀ f ∈ B, τ f ∈ B := by
    intro τ hτR hτa
    have : B ≤ B.comap ((τ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) := by
      refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
      · change τ f ∈ B; rw [hτR f hf]; exact (le_sup_left : C.R ≤ B) hf
      · rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hτa i
        change τ (a i) ∈ B; rw [hj]
        exact (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ B) (Algebra.subset_adjoin ⟨j, rfl⟩)
    exact fun f hf => this hf
  have hI : σ '' localHenselization (normValuation Ω) B = localHenselization (normValuation Ω) B :=
    image_localHenselization_of_isometry H hσ (hmap σ hR fun i => ⟨e i, ha i⟩)
      (fun f hf => by
        have := hmap σ.symm hRs (fun i => ⟨e.symm i, has i⟩) f hf
        exact this)
  have hIs : σ.symm '' localHenselization (normValuation Ω) B = localHenselization (normValuation Ω) B := by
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

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
