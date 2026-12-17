import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras IsLocalRing

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

theorem isRegularLocalRing_of_isRegularLocalRing_comap (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) {A : Subalgebra k Kb}
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) {h : K} (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) {R' : Subalgebra k K}
    (hR' : R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β A h))
    [IsLocalRing (R'.comap ι)] (hreg : IsRegularLocalRing (R'.comap ι)) : IsRegularLocalRing R' := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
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
  have hm : IsRegularLocalRing (Localization.AtPrime (IsLocalRing.maximalIdeal R)) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.atUnits R (IsLocalRing.maximalIdeal R).primeCompl
      (S := Localization.AtPrime (IsLocalRing.maximalIdeal R))
      (fun y hy => by
        by_contra hn
        exact hy ((IsLocalRing.mem_maximalIdeal _).2 hn))).toRingEquiv
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_mvPolynomial_of_comap R (Fin N) (p.comap e) (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hQc hm)
  have h2 : IsRegularLocalRing (Localization.AtPrime p) := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_ringEquiv_comap e p h1
  let _ : Algebra (adjoinVars ι β R) R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
