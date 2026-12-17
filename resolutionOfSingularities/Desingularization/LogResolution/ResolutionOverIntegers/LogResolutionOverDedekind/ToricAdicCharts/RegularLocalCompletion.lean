import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularToricPrimeAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.GRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

theorem isRegularAlgebra_localCompletion_of_mem_spec {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {ee m₀ : ℕ} {sb : Fin ee → Λ} {t : Fin m₀ → Λ} {ph : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red sb t ph) (A' : Subalgebra Λ K) (hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A') (R' : Subalgebra Λ K) [IsLocalRing R']
    (hR' : R' ∈ spec A') : CohenStructureAndGRings.IsRegularAlgebra R' (CohenStructureAndGRings.LocalCompletion R') := by
  obtain ⟨q, hq, rfl⟩ := hR'
  haveI := hq
  haveI : Algebra.FiniteType Λ A' := Subalgebra.fg_iff_finiteType A' |>.mp hA'.1
  have hQE := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.finiteTypeQuasiExcellent_of_frobeniusLiftBase hB A'
  letI : Algebra A' (localizationAt A' q) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A' q)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A' q) q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hq (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A' q)
  let e : Localization.AtPrime q ≃+* localizationAt A' q :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (localizationAt A' q)).toRingEquiv
  exact CohenStructureAndGRings.RegularityUnderCompletion.isRegularAlgebra_of_ringEquiv e (CohenStructureAndGRings.RegularityUnderCompletion.completionRingEquiv e) (CohenStructureAndGRings.RegularityUnderCompletion.completionRingEquiv_algebraMap e) (hQE.2.1 q)

theorem isLocalization_of_localizationAt_le {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) (PR Pu : Ideal A)
    [PR.IsPrime] [hPu : Pu.IsPrime] (hRu : localizationAt A PR ≤ localizationAt A Pu) [IsLocalRing (localizationAt A Pu)] :
    letI := (Subalgebra.inclusion hRu).toRingHom.toAlgebra
    IsLocalization ((maximalIdeal (localizationAt A Pu)).comap (Subalgebra.inclusion hRu).toRingHom).primeCompl
      (localizationAt A Pu) := by
  letI := (Subalgebra.inclusion hRu).toRingHom.toAlgebra
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun w => ?_, fun {x y} h => ?_⟩
  · obtain ⟨y, hy⟩ := y
    by_contra hne
    exact hy (show y ∈ Ideal.comap _ _ from Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hne))
  · letI iA : Algebra A (localizationAt A Pu) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A Pu)).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (localizationAt A Pu) Pu := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hPu (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A Pu)
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Pu.primeCompl w
    have hbu : IsUnit (algebraMap A (localizationAt A Pu) b) := IsLocalization.map_units (localizationAt A Pu) b
    have hb : (⟨(b : A), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A PR (b : A).2⟩ : localizationAt A PR) ∈
        ((maximalIdeal (localizationAt A Pu)).comap (Subalgebra.inclusion hRu).toRingHom).primeCompl := by
      intro hm
      have hm' : _ ∈ Ideal.comap _ _ := hm
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm'
      exact hm' hbu
    refine ⟨⟨⟨(a : K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A PR a.2⟩, ⟨_, hb⟩⟩, ?_⟩
    exact IsLocalization.mk'_spec (localizationAt A Pu) a b
  · refine ⟨1, ?_⟩
    have : x = y := Subalgebra.inclusion_injective hRu h
    rw [this]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus
