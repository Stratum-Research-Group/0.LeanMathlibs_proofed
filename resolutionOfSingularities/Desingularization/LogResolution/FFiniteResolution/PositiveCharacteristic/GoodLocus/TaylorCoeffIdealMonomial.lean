import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoeffIdealMonomiality
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GoodOpenLocus.TaylorCoefficientIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorCoefficientIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isHomogeneousIdeal_taylorCoefficientIdeal (hT : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties k) (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k) {j : ℕ} {G : TorusGrading k K j} {V : BirationalSpace k K}
    {π I : IdealSheaf k K} (hV : G.IsCoveredByGradedCharts V) (hπI : IsCoherentIdeal V π) (hπinv : G.IsHomogeneousIdeal V π) (hIdl : IsCoherentIdeal V (taylorCoefficientIdeal π I))
    (hπ : ∀ R, π R ⊆ R) (hpt : ∀ R ∈ V, IsPoint R) (hmono : ∀ R ∈ V, IsMonomialIdeal π (taylorCoefficientIdeal π I) R) :
    G.IsHomogeneousIdeal V (taylorCoefficientIdeal π I) := by
  obtain ⟨p, hp⟩ := hT.ex G
  refine (hT.invIdl_iff hp hV hIdl).2 fun R hR => ?_
  have hkR := hT.keeps_sp hp hV R hR
  have hkπ := (hT.invIdl_iff hp hV hπI).1 hπinv R hR
  obtain ⟨A, hA, -, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, -, ⟨f0, hf0S, hf0⟩, hS⟩ := hπI A hA hAV
  have hne : ∃ f ∈ π R, f ≠ 0 := ⟨f0, by rw [hS R hRA]; exact Submodule.subset_span hf0S, hf0⟩
  have hrad : ∀ f ∈ π R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (radicalIn R (π R)) (p.τ f) := fun f hf d =>
    ⟨hπ R (hkπ f hf d), 1, by rw [pow_one]; exact Submodule.subset_span (hkπ f hf d)⟩
  have key := hK.kspan p.τ hkR (S := taylorCoefficientIdeal π I R ∩ monomials π R) (T := taylorCoefficientIdeal π I R ∩ monomials π R) (fun m hm d => by
    obtain ⟨u, hu, -, hτ⟩ := hK.kmono p.τ p.id0 (hpt R hR) hkR (hπ R) hne hrad hm.2.1 hm.2.2.1 hm.2.2.2
    rw [hτ, MvPowerSeries.coeff_C_mul]
    have e : m * coeff d u = (⟨coeff d u, hu d⟩ : R) • m := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span hm))
  intro f hf
  have e := hmono R hR
  rw [e] at hf ⊢
  exact key f hf

end

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorCoefficientIdeals in
theorem taylorCoeffIdealMonomial_of_torusPresentationProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hG2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties k)
    (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties k) (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k) (hMo : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hLogChartTaylorMapUnique : LogChartTaylorMapExistsUnique k) (hTP : TaylorMapExistsUniqueAtPoint k) (hML : TaylorStableIdealMonomial k) (hMonomialsMemMono : MonomialsMemMono k)
    (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTC : TaylorMapsDifferByReparam k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hT : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties k) (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TaylorCoeffIdealMonomial k := by
  intro K _ _ j F W V I hMod hVo hVinv hgood hI
  obtain ⟨hWvar, -, -, hπQ, -, -⟩ := hMo.var hMod
  obtain ⟨J0, -, hWe⟩ := hMod
  have hVW : V ⊆ W := hVo.1
  have hVo' := hVo.2
  have hpt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVo' R hR; exact ⟨A, hA, hRA⟩
  have hπsub : ∀ R, pullback F.X F.π R ⊆ R := pullback_boundaryIdeal_subset F
  have hH : ∀ R ∈ V, HasTaylorMap (pullback F.X F.π) R := fun R hR => hasTaylorMap_of_isLogRegular hTP (hpt R hR) (hgood R hR)
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hπQ.1 A hA (hAV.trans hVW)
  have hπinv : F.G.IsHomogeneousIdeal V (pullback F.X F.π) := fun A hA hi hAV => hπQ.2.1 A hA hi (hAV.trans hVW)
  have hIdl := isCoherentIdeal_taylorCoefficientIdeal hB hSA hPowerSeriesHomExtensionLaws hTP hTC hGC hCG hLogChartTaylorMapUnique hpt hπsub hgood hI.1 hπV
  have hIsub : ∀ R ∈ V, I R ⊆ R := fun R hR => by
    obtain ⟨A, hA, hRA, hAV⟩ := hVo' R hR
    obtain ⟨S, -, hSA', -, hS⟩ := hI.1 A hA hAV
    rw [hS R hRA]
    exact spanIn_subset fun x hx => (hB.spec_iff.1 hRA).2.1 (hSA' hx)
  have hInv := isHomogeneousIdeal_taylorCoefficientIdeal hT hK hVinv hπV hπinv hIdl hπsub hpt
    (fun R hR => isMonomialIdeal_taylorCoefficientIdeal hSA hTP hML hMonomialsMemMono (hpt R hR) (hπsub R) (hIsub R hR) (hH R hR))
  have hpull : ∀ R S, R ∈ V → IsLocalSubalgebra S → Dominates S R →
      pullback F.X F.π S = spanIn S (pullback F.X F.π R) := by
    intro R S hRV hSl hd
    have hRW := hVW hRV
    rw [hWe] at hRW
    obtain ⟨R0, h0, -, -, -, -, -, -, d0⟩ := hRW
    have hRl : IsLocalSubalgebra R := (hB.pt (hpt R hRV)).1
    rw [pullback_eq_spanIn_of_dominates hB F.var subset_rfl h0 hSl (dominates_trans hd d0),
      pullback_eq_spanIn_of_dominates hB F.var subset_rfl h0 hRl d0, spanIn_spanIn_of_le hd.1]
  refine ⟨taylorCoefficientIdeal (pullback F.X F.π) I, ⟨hIdl, hInv, fun R hR => (hI.2.2 R hR).trans (radicalIn_mono (subset_taylorCoefficientIdeal hSA (hH R hR)))⟩,
    fun R hR => ⟨isTaylorCoeffIdeal_taylorCoefficientIdeal (hH R hR), isMonomialIdeal_taylorCoefficientIdeal hSA hTP hML hMonomialsMemMono (hpt R hR) (hπsub R) (hIsub R hR) (hH R hR)⟩, ?_⟩
  rintro V' ⟨m, hm, hmono, rfl⟩ S hS
  exact isLogRegular_and_isTaylorCoeffIdeal_of_mem_normalizedBlowup hB hN hSA hPowerSeriesHomExtensionLaws hTP hMonomialDivEqUnitMulMonomial hLogBlowupPointHasLogCoord hWvar hVW hVo' hH hπsub hpull hm hmono hS

end Desingularization.LogResolution.FFiniteRings.PDegree.GoodOpenLocus.TaylorCoefficientIdealMonomial
