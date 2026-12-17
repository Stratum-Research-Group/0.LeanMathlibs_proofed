import Desingularization.SemistableReduction.SncBlowups.MonomialIdealLogTranslation
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.TaylorNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.hasCoeffsIn_span_monomials_of_isLogTranslation (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTranslation c 1 τ) : ∀ f ∈ Desingularization.LogRegularModels.spanIn R T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f) := by
  intro f hf d
  have := (H.ms K j F F.X R T (H.sm K j F) hR g hT).1
    (Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn R T, ∃ d, g = coeff d (τ f)})
    ⟨c, τ, t0, tay, rfl⟩
  rw [← this]; exact subset_span ⟨f, hf, d, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.preservesCoeffs_of_isLogTranslation (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTranslation c 1 τ) : PreservesCoeffs τ R := by
  intro f hf d
  have := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.hasCoeffsIn_span_monomials_of_isLogTranslation H hR g (Set.singleton_subset_iff.2 (one_mem_monomials_pullback (F := F))) c τ t0 tay f
    (by rw [spanIn_singleton_one]; exact hf) d
  rwa [spanIn_singleton_one] at this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.isTaylorCoeffIdeal_eq_of_isMonomialIdeal (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R)
    {I MI : Desingularization.LogRegularModels.IdealSheaf k K} (hm : IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI R) (hI : Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I R) :
    MI R = I R := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have := (H.ms K j F F.X R (I R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (H.sm K j F) hR g Set.inter_subset_right).1 (MI R)
    ⟨c, τ, t0, tay, by beta_reduce; rw [e, ← hI]⟩
  rw [this, ← hI]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.isTaylorCoeffIdeal_integralClosure_eq_of_isMonomialIdeal (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hB : SubalgebraSpectrumProperties k) (hIc : IntegralClosureProperties k) (hK : CoeffPreservationProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K}
    (hR : R ∈ F.X) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) {J MI : Desingularization.LogRegularModels.IdealSheaf k K} (hm : IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) MI R)
    (hJ : Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) (sub : J R ⊆ R) : MI R = Desingularization.LogRegularModels.integralClosureIdeal R (J R) := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have kR := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.preservesCoeffs_of_isLogTranslation H hR g c τ t0 tay
  have kJ : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (τ f) := fun f hf d => by
    have hJ' : J R = Desingularization.LogRegularModels.spanIn R (J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) := hJ
    have := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.hasCoeffsIn_span_monomials_of_isLogTranslation H hR g Set.inter_subset_right c τ t0 tay f (hJ' ▸ hf) d
    exact subset_integralClosureIdeal R (J R) (hJ' ▸ this)
  have pt : IsPoint R := by obtain ⟨A, a, -, b, -⟩ := F.inv R hR; exact ⟨A, a, b⟩
  obtain ⟨-, nR, -, noe, -⟩ := hB.pt pt
  have kI := hK.kicl τ noe nR kR sub kJ
  rw [e]
  refine Set.Subset.antisymm ?_ ?_
  · rw [← (hIc.span (R := R) (I := J R)).1]
    exact span_mono (by rintro _ ⟨f, hf, d, rfl⟩; exact kI f hf d)
  · intro f hf
    refine subset_span ⟨f, hf, 0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, t0]

end Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
