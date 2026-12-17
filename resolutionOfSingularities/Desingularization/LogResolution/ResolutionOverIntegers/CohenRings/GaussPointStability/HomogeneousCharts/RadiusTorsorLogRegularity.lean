import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.TorusQuotientLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.RadiusTorsorInvariantChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightOfPieceElements
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PullbackRadical
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.FrobeniusLiftBasePrime
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BaseResidueCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] (red : Λ →+* κ)
  {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsInvariantChartOfRadiusTorsor_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsInvariantChartOfRadiusTorsor Λ p red s t φ := by
  intro hWB K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Wp Vp hW hV' hne hinv hr hTH hTO hWp hVp hne' hinv' hsnc
  haveI : CharZero Λ := hWB.charZero
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hWB
  have hG := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hWB
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hWB
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hWB
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hWB hFN
  have hsc' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_of_isRadiusTorsorFrame F.algebraMap_mem_boundaryIdeal hTO
  have H : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.TorsorDescentHypotheses F.toEquivariantBoundaryVariety W V' Nn Dd r T F' Wp Vp :=
    ⟨hW, hV', hne, hinv, hr, hTH, hTO, hWp, hVp, hne', hinv'⟩
  have hpc := HomogeneousPullbackSpan.hasWeight_of_mem_piece_snoc hTO
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.not_isUnit_prime_of_frobeniusLiftBase hWB, ?_⟩
  intro R hR
  obtain ⟨E, c, h₀, hE, hEi, hRE, hEV, huE, hfE, hh₀, hTE, hpg⟩ := HomogeneousPullbackSpan.exists_homogeneous_chart_pullback_eq_span hB hG hI hV H hsnc R hR
  have hERle : ∀ R₁ ∈ spec E, IsLocalSubalgebra R₁ ∧ E ≤ R₁ := fun R₁ h =>
    ⟨(hB.spec_iff.mp h).1, (hB.spec_iff.mp h).2.1⟩
  have hpiE : ∀ R₁ ∈ spec E, pullback F'.X F'.π R₁ = spanIn R₁ {algebraMap K K' h₀} := by
    intro R₁ h
    obtain ⟨R₂, -, -, he⟩ := hpg R₁ (hERle R₁ h).1 (hERle R₁ h).2
    exact he
  refine ⟨E, c, h₀, hRE, hEV, ?_, ?_, ?_, ?_⟩
  · exact
    { tr := hTO.1
      top := hTO.2.1
      pos := hr
      chart := hE
      inv := HomogeneousPullbackSpan.isWeightInvariant_of_isHomogeneous hpc hEi
      unit := huE
      f_mem := hfE
      f_ne := hh₀
      T_mem := hTE
      T_div := fun R₁ h => HomogeneousPullbackSpan.exists_pow_mem_span_of_mem_pullback hB hV hM H R₁ (hEV h) _ (by rw [hpiE R₁ h]; exact Submodule.subset_span rfl)
      p_mem := fun R₁ h => by
        obtain ⟨R₂, hR₂, hd₂, he⟩ := hpg R₁ (hERle R₁ h).1 (hERle R₁ h).2
        rw [← he]
        apply Submodule.subset_span
        refine ⟨R₂, hR₂, hd₂, ?_⟩
        have := F'.pπ R₂ hR₂
        rwa [hTO.2.2.2.2.1, F.pe] at this
      snc := fun R₁ h => by
        have h1 := (hsnc R₁ (hEV h)).1
        have h2 : principalIdeal (algebraMap K K' h₀) R₁ = pullback F'.X F'.π R₁ := (hpiE R₁ h).symm
        unfold IsSncAt at h1 ⊢
        rw [h2]; exact h1 }
  · intro R₁ h i
    rw [← hpiE R₁ h]
    obtain ⟨R₂, hR₂, hd₂, -⟩ := hpg R₁ (hERle R₁ h).1 (hERle R₁ h).2
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.algebraMap_mem_pullback_of_dominates hR₂ hd₂ (hsc' R₂ hR₂) i
  · intro R₁ h
    exact TranscendentalLastCoordinate.weightIdealProduct_eq_weightIdealRangeProduct F'.G T (fun w => HomogeneousPullbackSpan.weightIdeal_eq_weightIdeal_of_isHomogeneous hB hG hpc hTO.1 hEi h w) r
  · intro R₁ h R'' hR''
    obtain ⟨R₀, hR₀, jj, -, -, A', -, hR''A', hdom⟩ := hR''
    rw [Set.mem_singleton_iff] at hR₀
    subst hR₀
    have hl'' : IsLocalSubalgebra R'' := (hB.spec_iff.mp hR''A').1
    have hER'' : E ≤ R'' := (hERle R₀ h).2.trans hdom.1
    obtain ⟨R₂, hR₂, hd₂, he⟩ := hpg R'' hl'' hER''
    exact ⟨he, HomogeneousPullbackSpan.pullback_comapBase_eq_span hB hV hM hI H hl'' hR₂ hd₂ hh₀ he⟩

theorem radiusTorsorBlowupIsLogRegular_of_existsInvariantChart (hBr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsInvariantChartOfRadiusTorsor Λ p red s t φ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ := by
  intro hWB K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Wp Vp hW hV' hne hinv hr hTH hTO hWp hVp hne' hinv' hsnc
  obtain ⟨hK, hch⟩ := hBr hWB K K' j F W V' Nn Dd r T F' Wp Vp hW hV' hne hinv hr hTH hTO hWp hVp hne' hinv' hsnc
  have key : ∀ R ∈ normalizedBlowup Vp (weightIdealProduct F'.G r),
      IsLogRegularPrincipal (pullback F'.X F'.π) R ∧ IsLogRegularPrincipal (pullback F.X F.π) (comapBase (K := K) R) := by
    intro R hR
    obtain ⟨R₀, hR₀, jj, hj, hj0, A', hA', hRA', hdom⟩ := hR
    obtain ⟨E, c, f, hR₀E, -, hTS, hNn, hIS, hblow⟩ := hch R₀ hR₀
    have hIS₀ := hIS R₀ hR₀E
    have hRn : R ∈ normalizedBlowup {R₀} (weightIdealRangeProduct (K' := K) T r) :=
      ⟨R₀, rfl, jj, hIS₀ ▸ hj, hj0, A', by rw [← hIS₀]; exact hA', hRA', hdom⟩
    obtain ⟨hpu, hpd⟩ := hblow R₀ hR₀E R hRn
    obtain ⟨hg1, hg2⟩ := hC p κ red e m s t φ hWB hK K K' T E r c f hTS hNn R₀ hR₀E R hRn
    refine ⟨⟨?_, _, hpu⟩, ⟨?_, _, hpd⟩⟩
    · unfold IsLogRegular at hg1 ⊢
      rw [show pullback F'.X F'.π R = principalIdeal (algebraMap K K' f) R from hpu]; exact hg1
    · unfold IsLogRegular at hg2 ⊢
      rw [show pullback F.X F.π (comapBase (K := K) R) = principalIdeal f (comapBase (K := K) R) from hpd]; exact hg2
  refine ⟨fun R hR => (key R hR).1, ?_⟩
  rintro R ⟨R'', hR'', rfl⟩
  exact (key R'' hR'').2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
