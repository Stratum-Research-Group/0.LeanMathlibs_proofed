import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersAscent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas (PolynomialLocalization)

universe u

theorem isPartOfRegularSystemOfParameters_map_ringEquiv {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (e : A ≃+* B) {s : ℕ}
    {x : Fin s → A} (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  rw [RegularParameterDescent.isPartOfRegularSystemOfParameters_iff_mem_maximalIdeal_sq] at hx ⊢
  obtain ⟨h, hc⟩ := hx
  have hm : ∀ y : A, e y ∈ maximalIdeal B ↔ y ∈ maximalIdeal A := fun y => by
    rw [← map_ringEquiv_maximalIdeal e, Ideal.mem_map_of_equiv]
    exact ⟨fun ⟨z, hz, hze⟩ => e.injective hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  have hm2 : ∀ y : A, e y ∈ maximalIdeal B ^ 2 ↔ y ∈ maximalIdeal A ^ 2 := fun y => by
    rw [← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
    exact ⟨fun ⟨z, hz, hze⟩ => e.injective hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  refine ⟨fun l => (hm _).2 (h l), fun c' hc' l => ?_⟩
  have key : e (∑ l, e.symm (c' l) * x l) = ∑ l, c' l * e (x l) := by simp [map_sum]
  have := hc (fun l => e.symm (c' l)) ((hm2 _).1 (key ▸ hc')) l
  simpa using (hm _).2 this

theorem regularParametersAscendOfPolynomialLocalization : RegularParametersAscendOfPolynomialLocalization.{u} := by
  intro hAscentSpecialCase k _ Kb K _ _ _ _ N ι β hind hgen A h R' hA hh h0 hR' _ _ _ s x hx
  classical
  have hcx : ∀ (Q : Ideal (MvPolynomial (Fin N) (R'.comap ι))) [Q.IsPrime],
      Q.comap MvPolynomial.C = maximalIdeal (R'.comap ι) →
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => algebraMap (R'.comap ι) (PolynomialLocalization (R'.comap ι) N Q) (x l)) :=
    fun Q _ hQ' => hAscentSpecialCase _ N Q hQ' x hx
  have hB := subalgebraSpec_properties k
  have hS := mem_spec_adjoinVars_comap ι β hind hgen hA hh h0 hR'
  have hle : adjoinVars ι β (R'.comap ι) ≤ R' := (hB.spec_iff.1 hS).2.1
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hS
  let e := mvPolynomialEquivAdjoin ι β hind (R'.comap ι)
  have he : ∀ r : (R'.comap ι), ((e (algebraMap (R'.comap ι) (MvPolynomial (Fin N) (R'.comap ι)) r) : adjoinVars ι β (R'.comap ι)) : K) = ι r := by
    intro r
    rw [MvPolynomial.algebraMap_eq]
    exact evalOfSubalgebraCoeffs_C ι β (R'.comap ι) r
  have hQc : IsLocalRing.maximalIdeal (R'.comap ι) =
      (p.comap e).comap (algebraMap (R'.comap ι) (MvPolynomial (Fin N) (R'.comap ι))) := by
    ext r
    simp only [Ideal.mem_comap]
    rw [hpU, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, he, ← hB.isU_iff]
    refine not_congr ⟨fun h' => ⟨h'.1, (map_ne_zero ι).2 h'.2.1, ?_⟩, fun h' => isUnitIn_comap ι h'⟩
    have := h'.2.2
    change ι (r : Kb)⁻¹ ∈ R' at this
    rwa [map_inv₀] at this
  have hQ : (p.comap e).comap MvPolynomial.C = maximalIdeal (R'.comap ι) := by
    rw [hQc, MvPolynomial.algebraMap_eq]
  have h1 := hcx (p.comap e) hQ
  let φ1 : Localization.AtPrime (p.comap e) ≃+* Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p.comap e)) (Localization.AtPrime p) e
      (e.map_primeCompl_comap_eq p)
  let _ : Algebra (adjoinVars ι β (R'.comap ι)) R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let φ2 : Localization.AtPrime p ≃+* R' :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').toRingEquiv
  have h2 := isPartOfRegularSystemOfParameters_map_ringEquiv (φ1.trans φ2) h1
  convert h2 using 2 with l
  have k1 : ∀ q, φ1 (algebraMap (MvPolynomial (Fin N) (R'.comap ι)) (PolynomialLocalization (R'.comap ι) N (p.comap e)) q) =
      algebraMap (adjoinVars ι β (R'.comap ι)) (Localization.AtPrime p) (e q) := fun q =>
    IsLocalization.ringEquivOfRingEquiv_eq _ q
  have k2 : ∀ y, φ2 (algebraMap (adjoinVars ι β (R'.comap ι)) (Localization.AtPrime p) y) =
      algebraMap (adjoinVars ι β (R'.comap ι)) R' y := fun y =>
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').commutes y
  apply Subtype.ext
  rw [IsScalarTower.algebraMap_apply (R'.comap ι) (MvPolynomial (Fin N) (R'.comap ι))
    (PolynomialLocalization (R'.comap ι) N (p.comap e)), RingEquiv.trans_apply, k1, k2]
  exact (he (x l)).symm

theorem partOfRegularSystemOfParametersAscends (k : Type u) [Field k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends k :=
  regularParametersAscendOfPolynomialLocalization regularParametersAscendToPolynomialLocalization k

end AscendingCharts.BlowupProjection.ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
