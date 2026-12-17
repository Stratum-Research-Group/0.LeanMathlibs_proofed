import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersComap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

open IsLocalRing Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas (PolynomialLocalization)

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

theorem exists_polynomialLocalization_ringEquiv (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) {A : Subalgebra k Kb} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A)
    {h : K} (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) {R' : Subalgebra k K} (hR' : R' ∈ spec (productChart ι β A h))
    [IsLocalRing (R'.comap ι)] :
    ∃ (P : Ideal (MvPolynomial (Fin N) (R'.comap ι))) (_ : P.IsPrime) (φ : PolynomialLocalization (R'.comap ι) N P ≃+* R'),
      P.comap MvPolynomial.C = maximalIdeal (R'.comap ι) ∧
      ∀ r : R'.comap ι, ((φ (algebraMap (R'.comap ι) (PolynomialLocalization (R'.comap ι) N P) r) : R') : K) = ι r := by
  have hB := subalgebraSpec_properties k
  set R := R'.comap ι with hRdef
  have hS := mem_spec_adjoinVars_comap ι β hind hgen hA hh h0 hR'
  have hle : adjoinVars ι β R ≤ R' := (hB.spec_iff.1 hS).2.1
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hS
  let e := mvPolynomialEquivAdjoin ι β hind R
  have he : ∀ r : R, ((e (algebraMap R (MvPolynomial (Fin N) R) r) : adjoinVars ι β R) : K) = ι r := by
    intro r
    rw [MvPolynomial.algebraMap_eq]
    exact evalOfSubalgebraCoeffs_C ι β R r
  have hQc : IsLocalRing.maximalIdeal R =
      (p.comap e).comap (algebraMap R (MvPolynomial (Fin N) R)) := by
    ext r
    simp only [Ideal.mem_comap]
    rw [hpU, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, he, ← hB.isU_iff]
    refine not_congr ⟨fun h' => ⟨h'.1, (map_ne_zero ι).2 h'.2.1, ?_⟩, fun h' => isUnitIn_comap ι h'⟩
    have := h'.2.2
    change ι (r : Kb)⁻¹ ∈ R' at this
    rwa [map_inv₀] at this
  let _ : Algebra (adjoinVars ι β R) R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let φ1 : Localization.AtPrime (p.comap e) ≃+* Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p.comap e)) (Localization.AtPrime p) e
      (e.map_primeCompl_comap_eq p)
  let φ2 := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R'
  refine ⟨p.comap e, inferInstance, φ1.trans φ2.toRingEquiv, ?_, fun r => ?_⟩
  · rw [hQc, MvPolynomial.algebraMap_eq]
  · have h1 : algebraMap R (PolynomialLocalization R N (p.comap e)) r =
        algebraMap (MvPolynomial (Fin N) R) (Localization.AtPrime (p.comap e)) (algebraMap R _ r) :=
      IsScalarTower.algebraMap_apply _ _ _ r
    have h2 : φ1 (algebraMap (MvPolynomial (Fin N) R) (Localization.AtPrime (p.comap e)) (algebraMap R _ r)) =
        algebraMap (adjoinVars ι β R) (Localization.AtPrime p) (e (algebraMap R _ r)) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    have h3 := φ2.commutes (e (algebraMap R (MvPolynomial (Fin N) R) r))
    rw [RingEquiv.trans_apply, h1, h2]
    change ((φ2 (algebraMap (adjoinVars ι β R) (Localization.AtPrime p) (e (algebraMap R _ r))) : R') : K) = ι r
    rw [h3]
    exact he r

end AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
