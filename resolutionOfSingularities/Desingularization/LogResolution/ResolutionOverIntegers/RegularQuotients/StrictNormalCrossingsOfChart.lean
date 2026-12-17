import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.StrictNormalCrossingsParameters
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.StrictNormalCrossingsBundleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open scoped BigOperators
universe u

namespace StrictNormalCrossingsOfChart

theorem isSncAtPrime_of_isNormalAffineChart {Λ K : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (A : Subalgebra Λ K) (π : IdealSheaf Λ K) (g : A) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hS : ∀ R ∈ spec A, IsStrictNormalCrossingsPrincipal π R)
    (hg : ∀ R ∈ spec A, π R = spanIn R {((g : A) : K)}) (Q : Ideal A) [hQ : Q.IsPrime] : IsSncAtPrime Q g := by
  classical
  have hRs : localizationAt A Q ∈ spec A := ⟨Q, hQ, rfl⟩
  have hAR : A ≤ localizationAt A Q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A Q
  obtain ⟨hloc, hreg, s, x, α, hx, hα, hπ⟩ := exists_isPartOfRegularSystemOfParameters_of_isSncAt (MonomialDegreeIdeal.isRegularLocalRingOfSnc Λ) π (localizationAt A Q) ⟨A, hA, hRs⟩
    ((g : A) : K) (hAR g.2) (hS _ hRs).1 (hg _ hRs)
  let _ : Algebra A (localizationAt A Q) := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt A Q) Q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hQ hAR
  let e : Localization.AtPrime Q ≃ₐ[A] localizationAt A Q := IsLocalization.algEquiv Q.primeCompl _ _
  let f : localizationAt A Q ≃+* Localization.AtPrime Q := e.symm.toRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv f, s, fun l => f (x l), α, GradedChartRing.isPartOfRegularSystemOfParameters_map_ringEquiv f hx, hα, ?_⟩
  have hgR : algebraMap A (Localization.AtPrime Q) g = f ⟨((g : A) : K), hAR g.2⟩ :=
    (e.symm.commutes g).symm
  have h1 : spanIn (localizationAt A Q) {((g : A) : K)} = spanIn (localizationAt A Q) {((∏ l, x l ^ α l : localizationAt A Q) : K)} :=
    (hg _ hRs).symm.trans hπ
  have hspanR : Ideal.span {(⟨((g : A) : K), hAR g.2⟩ : localizationAt A Q)} = Ideal.span {∏ l, x l ^ α l} := by
    apply le_antisymm <;>
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, SncPrincipalIffRegularMonomial.mem_ideal_span_iff_mem_spanIn, Set.image_singleton]
    · rw [← h1]; exact Submodule.subset_span rfl
    · rw [h1]; exact Submodule.subset_span rfl
  have h2 := congrArg (Ideal.map f) hspanR
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_prod] at h2
  rw [hgR, h2]
  simp only [map_pow]

end StrictNormalCrossingsOfChart

theorem ringStrictNormalCrossingsOfChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RingStrictNormalCrossingsOfChart Λ := by
  intro K _ _ _ A π g hA hS hg Q _
  exact StrictNormalCrossingsOfChart.isSncAtPrime_of_isNormalAffineChart A π g hA hS hg Q

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
