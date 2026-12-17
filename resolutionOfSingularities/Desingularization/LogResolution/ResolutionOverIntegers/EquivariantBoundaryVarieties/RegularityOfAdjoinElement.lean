import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety IsLocalRing Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem polynomialEquivAdjoin_C (A : Subalgebra k K) {μ : K'} (htr : Transcendental K μ) (a : A) :
    ((polynomialEquivAdjoin A htr (C a) : adjoinElement A μ) : K') = algebraMap K K' (a : K) := by
  show (C a).eval₂ (inclusionToExtension (K' := K') A) μ = _
  rw [eval₂_C]; rfl

theorem isRegularLocalRing_of_adjoinElement_le [FaithfulSMul k K] (hB : ChartAxioms k) {R : Subalgebra k K} [IsRegularLocalRing R] {μ : K'}
    (htr : Transcendental K μ) {R' : Subalgebra k K'} (hle : adjoinElement R μ ≤ R') (hspec : R' ∈ spec (adjoinElement R μ))
    (hdom : ∀ r ∈ R, IsUnitIn R' (algebraMap K K' r) → IsUnitIn R r) : IsRegularLocalRing R' := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hspec
  letI : Algebra (adjoinElement R μ) R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R' p := hloc
  let e := polynomialEquivAdjoin R htr
  let P : Ideal R[X] := p.comap e
  have hmax : P.comap (C : R →+* R[X]) = maximalIdeal R := by
    ext r
    show e (C r) ∈ p ↔ _
    rw [hpU, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff, polynomialEquivAdjoin_C]
    constructor
    · intro h hU
      apply h
      have hr : algebraMap K K' (r : K) ∈ R' := hle (mapToExtensionField_le_adjoinElement R μ (algebraMap_mem_mapToExtensionField r.2))
      refine ⟨hr, (_root_.map_ne_zero _).2 hU.2.1, ?_⟩
      rw [← map_inv₀]; exact hle (mapToExtensionField_le_adjoinElement R μ (algebraMap_mem_mapToExtensionField hU.2.2))
    · intro h hU; exact h (hdom _ r.2 hU)
  have hreg := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R P hmax
  have e1 := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime p) e
    (e.map_primeCompl_comap_eq p)
  have e2 := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R').toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv (e1.trans e2)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionRegularity
