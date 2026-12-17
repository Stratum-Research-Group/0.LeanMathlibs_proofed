import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KaehlerSpanOfMonomialParameters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable {Λ K : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_prime_eq_localizationAt_of_mem_spec {A R : Subalgebra Λ K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R ∈ spec A) :
    ∃ (hAR : A ≤ R) (P : Ideal A) (_ : P.IsPrime), R = localizationAt A P ∧ IsLocalRing R ∧ IsNoetherianRing R ∧
      (∀ a : A, a ∈ P ↔ ¬ IsUnitIn R a) ∧
      ∀ z : R, ∃ x s : A, IsUnit (Subalgebra.inclusion hAR s) ∧ z * Subalgebra.inclusion hAR s = Subalgebra.inclusion hAR x := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  obtain ⟨P, hP, hPu, hRP, hloc⟩ := hB.atPrime hAR hR
  letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  haveI := hloc
  haveI : IsNoetherianRing A := (hB.chart hA).1
  refine ⟨hAR, P, hP, hRP, IsLocalization.AtPrime.isLocalRing R P, IsLocalization.isNoetherianRing P.primeCompl R
    inferInstance, hPu, fun z => ?_⟩
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj P.primeCompl z
  exact ⟨x, s, IsLocalization.map_units R s, hxs⟩

theorem le_away (A : Subalgebra Λ K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem exists_isUnit_mul_eq_inclusion_away {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    ∀ z : away A f, ∃ x s : A, IsUnit (Subalgebra.inclusion (le_away A f) s) ∧
      z * Subalgebra.inclusion (le_away A f) s = Subalgebra.inclusion (le_away A f) x := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  intro z
  obtain ⟨n, hn⟩ := (hB.mem_away hf hf0).1 z.2
  refine ⟨⟨_, hn⟩, ⟨f ^ n, A.pow_mem hf n⟩, ?_, Subtype.ext ?_⟩
  · have hinv : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹ ^ n, (away A f).pow_mem hinv n⟩, Subtype.ext ?_⟩
    show f ^ n * f⁻¹ ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ hf0, one_pow]
  · show (z : K) * f ^ n = f ^ n * z
    ring

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
