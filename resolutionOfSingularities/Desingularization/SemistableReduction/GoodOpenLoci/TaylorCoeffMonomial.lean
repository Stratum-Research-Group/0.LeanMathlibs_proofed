import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffIdealMonomial
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.OneParameterFlows.TaylorCoeffMonomiality
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorCoeffSpans
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isInvariantIdeal_taylorCoeffSpan (hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {V : Desingularization.LogRegularModels.Model k K}
    {π I : Desingularization.LogRegularModels.IdealSheaf k K} (hV : G.IsCoveredByInvariantCharts V) (hπI : Desingularization.LogRegularModels.IsCoherentIdeal V π) (hπinv : G.IsInvariantIdeal V π) (hIdl : Desingularization.LogRegularModels.IsCoherentIdeal V (taylorCoeffSpan π I))
    (hπ : ∀ R, π R ⊆ R) (hpt : ∀ R ∈ V, IsPoint R) (hmono : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal π (taylorCoeffSpan π I) R) :
    G.IsInvariantIdeal V (taylorCoeffSpan π I) := by
  obtain ⟨p, hp⟩ := hT.ex G
  refine (hT.invIdl_iff hp hV hIdl).2 fun R hR => ?_
  have hkR := hT.keeps_sp hp hV R hR
  have hkπ := (hT.invIdl_iff hp hV hπI).1 hπinv R hR
  obtain ⟨A, hA, -, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, -, ⟨f0, hf0S, hf0⟩, hS⟩ := hπI A hA hAV
  have hne : ∃ f ∈ π R, f ≠ 0 := ⟨f0, by rw [hS R hRA]; exact Submodule.subset_span hf0S, hf0⟩
  have hrad : ∀ f ∈ π R, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (p.τ f) := fun f hf d =>
    ⟨hπ R (hkπ f hf d), 1, by rw [pow_one]; exact Submodule.subset_span (hkπ f hf d)⟩
  have key := hK.kspan p.τ hkR (S := taylorCoeffSpan π I R ∩ Desingularization.LogRegularModels.monomials π R) (T := taylorCoeffSpan π I R ∩ Desingularization.LogRegularModels.monomials π R) (fun m hm d => by
    obtain ⟨u, hu, -, hτ⟩ := hK.kmono p.τ p.id0 (hpt R hR) hkR (hπ R) hne hrad hm.2.1 hm.2.2.1 hm.2.2.2
    rw [hτ, MvPowerSeries.coeff_C_mul]
    have e : m * coeff d u = (⟨coeff d u, hu d⟩ : R) • m := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span hm))
  intro f hf
  have e := hmono R hR
  rw [e] at hf ⊢
  exact key f hf

end

open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorCoeffSpans in
theorem taylorCoeffIdealMonomial_of_hasTorusPresentations (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG2 : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hN2 : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k) (hGC : ExistsLogChartNearPoint k)
    (hCG : LogChartPointHasLogCoord k) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hML : TaylorStableIdealMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k)
    (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtensionProperties : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hTC : TaylorMapUniqueUpToReparametrization k) (hLogBlowupReparam : LogBlowupPointReparametrization k) (hMonomialDivisorUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k)
    (hT : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) : Desingularization.SemistableReduction.BallPresentations.TaylorCoeffIdealMonomial k := by
  intro K _ _ j F W V I hMod hVo hVinv hgood hI
  obtain ⟨hWvar, -, -, hπQ, -, -⟩ := hMo.var hMod
  obtain ⟨J0, -, hWe⟩ := hMod
  have hVW : V ⊆ W := hVo.1
  have hVo' := hVo.2
  have hpt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVo' R hR; exact ⟨A, hA, hRA⟩
  have hπsub : ∀ R, Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R := pull_frame_subset F
  have hH : ∀ R ∈ V, HasTaylorMap (Desingularization.LogRegularModels.pullback F.X F.π) R := fun R hR => hasTaylorMap_of_isPoint hTP (hpt R hR) (hgood R hR)
  have hπV : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := fun A hA hAV => hπQ.1 A hA (hAV.trans hVW)
  have hπinv : F.G.IsInvariantIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := fun A hA hi hAV => hπQ.2.1 A hA hi (hAV.trans hVW)
  have hIdl := isIdealSheaf_taylorCoeffSpan hB hSA hDeformationExtensionProperties hTP hTC hGC hCG hLogChartTaylorExistsUnique hpt hπsub hgood hI.1 hπV
  have hIsub : ∀ R ∈ V, I R ⊆ R := fun R hR => by
    obtain ⟨A, hA, hRA, hAV⟩ := hVo' R hR
    obtain ⟨S, -, hSA', -, hS⟩ := hI.1 A hA hAV
    rw [hS R hRA]
    exact spanIn_subset fun x hx => (hB.spec_iff.1 hRA).2.1 (hSA' hx)
  have hInv := isInvariantIdeal_taylorCoeffSpan hT hK hVinv hπV hπinv hIdl hπsub hpt
    (fun R hR => isMonomialIdeal_taylorCoeffSpan hSA hTP hML hMonoidMonomialsAreMonomial (hpt R hR) (hπsub R) (hIsub R hR) (hH R hR))
  have hpull : ∀ R S, R ∈ V → IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R →
      Desingularization.LogRegularModels.pullback F.X F.π S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X F.π R) := by
    intro R S hRV hSl hd
    have hRW := hVW hRV
    rw [hWe] at hRW
    obtain ⟨R0, h0, -, -, -, -, -, -, d0⟩ := hRW
    have hRl : IsLocalSubalgebra R := (hB.pt (hpt R hRV)).1
    rw [pull_eq_spanIn_of_dominates hB F.var subset_rfl h0 hSl (dominates_trans hd d0),
      pull_eq_spanIn_of_dominates hB F.var subset_rfl h0 hRl d0, spanIn_spanIn_of_le hd.1]
  refine ⟨taylorCoeffSpan (Desingularization.LogRegularModels.pullback F.X F.π) I, ⟨hIdl, hInv, fun R hR => (hI.2.2 R hR).trans (rad_mono (subset_taylorCoeffSpan hSA (hH R hR)))⟩,
    fun R hR => ⟨isTaylorCoeffIdeal_taylorCoeffSpan (hH R hR), isMonomialIdeal_taylorCoeffSpan hSA hTP hML hMonoidMonomialsAreMonomial (hpt R hR) (hπsub R) (hIsub R hR) (hH R hR)⟩, ?_⟩
  rintro V' ⟨m, hm, hmono, rfl⟩ S hS
  exact good_and_isTaylorCoeffIdeal_of_mem_normalizedBlowup hB hN hSA hDeformationExtensionProperties hTP hMonomialDivisorUnitTimesMonomial hLogBlowupReparam hWvar hVW hVo' hH hπsub hpull hm hmono hS

end Desingularization.SemistableReduction.OneParameterFlows.TaylorCoeffMonomiality
