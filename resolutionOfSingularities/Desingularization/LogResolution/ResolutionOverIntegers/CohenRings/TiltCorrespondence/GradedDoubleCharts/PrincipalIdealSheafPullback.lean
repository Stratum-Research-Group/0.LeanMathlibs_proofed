import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartRingNormality
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryConnectedness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncOfRegularMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  IsLocalRing
universe u

variable {kb : Type u} [Field kb] {D : Type u} [CommRing D] [IsDomain D] [Algebra kb D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame.exists_isPrime_isLocalization_of_mem_spec {R : Subalgebra kb (FractionRing D)} (hR : R ∈ spec (chartRing kb D)) :
    ∃ (hle : chartRing kb D ≤ R) (p : Ideal (chartRing kb D)) (_ : p.IsPrime), (∀ a : chartRing kb D, a ∈ p ↔ ¬ IsUnitIn R a) ∧
      @IsLocalization.AtPrime (chartRing kb D) _ R _ (Subalgebra.inclusion hle).toRingHom.toAlgebra p _ := by
  have hle : chartRing kb D ≤ R := NormalAffineChart.le_of_mem_spec hR
  obtain ⟨p, hp, hpU, -, hloc⟩ := (chartAxioms_of_isNoetherianRing kb).atPrime hle hR
  exact ⟨hle, p, hp, hpU, hloc⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame.isStrictNormalCrossingsPrincipal_of_mem_spec (g : D) (hsnc : ∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q g)
    {R : Subalgebra kb (FractionRing D)}
    (hR : R ∈ spec (chartRing kb D)) : IsStrictNormalCrossingsPrincipal (principalIdealSheaf g) R := by
  obtain ⟨hle, p, hp, -, hloc⟩ := exists_isPrime_isLocalization_of_mem_spec hR
  let _ : Algebra (chartRing kb D) R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R p := hloc
  let jR : D ≃+* chartRing kb D := (equivChartRing kb D).toRingEquiv
  obtain ⟨hreg, s, x, α, hx, hα, hspan⟩ := hsnc (p.comap jR)
  let e : Localization.AtPrime (p.comap jR) ≃+* R :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p.comap jR)) R jR
      (jR.map_primeCompl_comap_eq p)
  have : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv e
  have h2 : Ideal.span {e (algebraMap D _ g)} = Ideal.span {∏ l, e (x l) ^ α l} := by
    have := congrArg (Ideal.map e) hspan
    simpa [Ideal.map_span, map_prod, map_pow] using this
  have hg : ((e (algebraMap D _ g) : R) : FractionRing D) = algebraMap D (FractionRing D) g := by
    simp only [e]; erw [IsLocalization.ringEquivOfRingEquiv_eq]; rfl
  have hπ : principalIdealSheaf g R = spanIn R {((∏ l, e (x l) ^ α l : R) : FractionRing D)} := by
    unfold principalIdealSheaf; rw [← hg]; exact spanIn_singleton_eq_of_span_eq h2
  exact SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial (principalIdealSheaf g) R s (fun l => e (x l)) α (isPartOfRegularSystemOfParameters_map_ringEquiv e hx) hα hπ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame.pullback_principalIdealSheaf (g : D) {R : Subalgebra kb (FractionRing D)} (hR : R ∈ spec (chartRing kb D)) :
    pullback (spec (chartRing kb D)) (principalIdealSheaf g) R = spanIn R {algebraMap D (FractionRing D) g} := by
  unfold pullback principalIdealSheaf spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R0, -, hdom, hf⟩
    exact NormalAffineChart.mem_span_of_le hdom.1 hf
  · apply Submodule.span_mono
    rw [Set.singleton_subset_iff]
    exact ⟨R, hR, NormalAffineChart.dominates_refl R, Submodule.subset_span rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame.exists_mem_spec_one_not_mem_pullback_of_not_isUnit (g : D) (hg : ¬ IsUnit g) :
    ∃ R ∈ spec (chartRing kb D), (1 : FractionRing D) ∉ pullback (spec (chartRing kb D)) (principalIdealSheaf g) R := by
  have hne : Ideal.span {equivChartRing kb D g} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun h => hg ((MulEquiv.isUnit_map (equivChartRing kb D).toMulEquiv).1 h)
  obtain ⟨P, hP, hgP⟩ := Ideal.exists_le_maximal _ hne
  have hRs : localizationAt (chartRing kb D) P ∈ spec (chartRing kb D) := ⟨P, hP.isPrime, rfl⟩
  refine ⟨_, hRs, fun h1 => ?_⟩
  rw [pullback_principalIdealSheaf g hRs] at h1
  have hgP' : equivChartRing kb D g ∈ P := hgP (Ideal.mem_span_singleton_self _)
  apply (AwayLocalization.isUnitIn_localizationAt_iff hP.isPrime (equivChartRing kb D g)).1 _ hgP'
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have hr' : (r : FractionRing D) * algebraMap D (FractionRing D) g = 1 := by
    simpa [Subalgebra.smul_def] using hr
  refine ⟨NormalAffineChart.le_of_mem_spec hRs (algebraMap_mem_chartRing g), right_ne_zero_of_mul_eq_one hr', ?_⟩
  rw [show ((equivChartRing kb D g : chartRing kb D) : FractionRing D) = algebraMap D (FractionRing D) g from rfl,
    inv_eq_of_mul_eq_one_left hr']
  exact r.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame
