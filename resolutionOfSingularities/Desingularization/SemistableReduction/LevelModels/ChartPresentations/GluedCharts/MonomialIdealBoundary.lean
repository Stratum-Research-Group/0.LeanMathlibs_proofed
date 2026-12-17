import Desingularization.SemistableReduction.SncBlowups.MonomialIdealLogTranslation
import Desingularization.SemistableReduction.SncBlowups.MonomialIdealOperations
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.TaylorNormBounds
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureAndGluingProperties
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.CenterOnNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.PrincipalizingMonomialBlowup
import Desingularization.SemistableReduction.Patching.BoundsSameQIdeals
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm

open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
open Submodule
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding Hypotheses subset_of_isCoherentIdeal spanIn_singleton_one subset_integralClosureIdeal
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem good_congr_boundary {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (g : Desingularization.LogRegularModels.IsLogRegular π R) : Desingularization.LogRegularModels.IsLogRegular π' R := by
  unfold Desingularization.LogRegularModels.IsLogRegular at *
  rw [← e]
  exact g

theorem monomials_congr_boundary {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : Desingularization.LogRegularModels.monomials π R = Desingularization.LogRegularModels.monomials π' R := by
  unfold Desingularization.LogRegularModels.monomials
  rw [e]

theorem isMonomial_congr_boundary {π π' J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (h : Desingularization.LogRegularModels.IsMonomialIdeal π J R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π' J R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at *
  rw [← monomials_congr_boundary e]
  exact h

theorem isMonomial_congr_ideal {π I J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : I R = J R) (h : Desingularization.LogRegularModels.IsMonomialIdeal π I R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at *
  rw [← e]
  exact h

theorem isAdmissibleIdeal_of_subset {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (hV : V ⊆ F.X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a s => hJ.1 A a (s.trans hV), fun A a i s => hJ.2.1 A a i (s.trans hV),
    fun R hR => hJ.2.2 R (hV hR)⟩

theorem coefIn_spanIn_monomials_of_isTaylor (H : SemistableReductionHypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTranslation c 1 τ) : ∀ f ∈ Desingularization.LogRegularModels.spanIn R T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f) := by
  intro f hf d
  have := (H.ms K j F F.X R T (H.sm K j F) hR g hT).1
    (Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn R T, ∃ d, g = coeff d (τ f)}) ⟨c, τ, t0, tay, rfl⟩
  rw [← this]
  exact subset_span ⟨f, hf, d, rfl⟩

theorem one_mem_monomials {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} : (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  refine ⟨one_mem R, one_ne_zero, fun x hx => ?_⟩
  have xR : x ∈ R := mem_of_mem_span_of_subset (fun y hy => by
    obtain ⟨R', hR', d, e⟩ := hy
    exact d.1 (Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.subset_of_isCoherentIdeal F.inv F.idl hR' e)) x hx
  exact ⟨xR, 1, by rw [pow_one, spanIn_one]; exact xR⟩

theorem preservesCoeffs_of_isLogTranslation (H : SemistableReductionHypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTranslation c 1 τ) : PreservesCoeffs τ R := by
  intro f hf d
  have := coefIn_spanIn_monomials_of_isTaylor H hR g (Set.singleton_subset_iff.2 (one_mem_monomials (F := F))) c τ t0 tay f
    (by rw [spanIn_one]; exact hf) d
  rwa [spanIn_one] at this

theorem eq_of_isMonomial (H : SemistableReductionHypotheses k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K} (hR : R ∈ F.X) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R)
    {I MI : Desingularization.LogRegularModels.IdealSheaf k K} (hm : IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI R) (hI : Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I R) : MI R = I R := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have := (H.ms K j F F.X R (I R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (H.sm K j F) hR g Set.inter_subset_right).1 (MI R)
    ⟨c, τ, t0, tay, by beta_reduce; rw [e, ← hI]⟩
  rw [this, ← hI]

theorem eq_integralClosureIdeal_of_isMonomial (H : SemistableReductionHypotheses k) (hB : SubalgebraSpectrumProperties k) (hIc : IntegralClosureProperties k) (hK : CoeffPreservationProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R : Subalgebra k K}
    (hR : R ∈ F.X) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) {J MI : Desingularization.LogRegularModels.IdealSheaf k K} (hm : IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) MI R)
    (hJ : Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) (sub : J R ⊆ R) : MI R = Desingularization.LogRegularModels.integralClosureIdeal R (J R) := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have kR := preservesCoeffs_of_isLogTranslation H hR g c τ t0 tay
  have kJ : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (τ f) := fun f hf d => by
    have hJ' : J R = Desingularization.LogRegularModels.spanIn R (J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) := hJ
    have := coefIn_spanIn_monomials_of_isTaylor H hR g Set.inter_subset_right c τ t0 tay f (hJ' ▸ hf) d
    exact Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup.subset_integralClosureIdeal R (J R) (hJ' ▸ this)
  have pt : IsPoint R := by
    obtain ⟨A, a, -, b, -⟩ := F.inv R hR
    exact ⟨A, a, b⟩
  obtain ⟨-, nR, -, noe, -⟩ := hB.pt pt
  have kI := hK.kicl τ noe nR kR sub kJ
  rw [e]
  refine Set.Subset.antisymm ?_ ?_
  · rw [← (hIc.span (R := R) (I := J R)).1]
    exact span_mono (by rintro _ ⟨f, hf, d, rfl⟩; exact kI f hf d)
  · intro f hf
    refine subset_span ⟨f, hf, 0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, t0]

end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.MonomialIdealNorm
