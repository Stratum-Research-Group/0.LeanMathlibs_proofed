import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.IdealOfSet
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiAvoidsMinimalPrimes
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_of_pow_mul_mem {cπ : K} {nπ : Fin r → ℤ} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {D1 : Fin r}
    (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D1 ∈ R) (k0 : ℕ) (g : R) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπ ^ k0 * g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D1 R cπ nπ) : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D1 R cπ nπ := by
  obtain ⟨N, hN, c, hcR, M, heq⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow hc hπ D1 hu _).1 h
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow hc hπ D1 hu g).2 ⟨N, hN, c, hcR, k0 * N + M, ?_⟩
  rw [← heq]
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement]
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow, mul_pow, ← pow_mul, pow_add]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement_notMem_minimalPrimes {cπ : K} {nπ : Fin r → ℤ} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {D1 : Fin r}
    (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D1 ∈ R) {P : Ideal R} (hP : P ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D1 R cπ nπ).minimalPrimes) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπ ∉ P := by
  intro hpP
  obtain ⟨y, hy, hxy⟩ := Ideal.iUnion_minimalPrimes.subset (Set.mem_biUnion hP hpP)
  obtain ⟨n, hn⟩ := hxy
  rw [mul_pow] at hn
  exact hy ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_of_pow_mul_mem hc hπ hu n _ hn⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiAvoidsMinimalPrimes
