import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalGradedImages
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransforms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalWeightZero
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildDivisorIdeal
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_divisorIdeal_generators {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hf : single μ a ∈ X) {c : K} {n : Fin r → ℤ} (hc : c ≠ 0) (hnX : single n c ∈ X) {D D₀ : Fin r}
    (hDD : D₀ ≠ D) {τD : K} (hτ : τD ≠ 0) (hτX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D τD ∈ X)
    (hτX' : single (-(2 • Pi.single D (1 : ℤ))) τD⁻¹ ∈ X)
    (hgen : ∀ {g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}, g ∈ X → ∀ {N : ℕ} {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}, h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X c n → g ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D₀ * h → 0 < N →
      g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)
    (hstr : ∀ {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G → ∃ M : ℕ, 0 < M ∧ ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X c n, x ^ M = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D₀ * h) :
    (fun x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ''
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (c ^ 2 * τD ^ (-(n D))) (2 • n - (n D) • (2 • Pi.single D 1)) :
          Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) := by
  have hpch : (single (2 • n - (n D) • (2 • Pi.single D 1)) (c ^ 2 * τD ^ (-(n D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      single n c ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, single_pow, single_mul_single, neg_smul, sub_eq_add_neg]
  have hich : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c ^ 2 * τD ^ (-(n D))) (2 • n - (n D) • (2 • Pi.single D 1)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (n D) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, single_pow, single_mul_single, mul_inv, inv_pow, ← zpow_neg, neg_neg]
    congr 1
    abel
  have htX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) ∈ X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem hτ hτX hτX' _
  have htiX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (n D) ∈ X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem hτ hτX hτX' _
  have hcc : c ^ 2 * τD ^ (-(n D)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) (zpow_ne_zero _ hτ)
  have hpW : (single (2 • n - (n D) • (2 • Pi.single D 1)) (c ^ 2 * τD ^ (-(n D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_weightZeroSubalgebra (by simp; ring) _
  have hoffle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (c ^ 2 * τD ^ (-(n D))) (2 • n - (n D) • (2 • Pi.single D 1)) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X c n := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hx.1) (Set.singleton_subset_iff.2 ?_))
    rw [hich]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted htiX)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨N, h, hh, he, hN⟩ := hg
      exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).2 ⟨hgen g.2.1 (hoffle hh) he hN, g.2.2⟩
    | zero => exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.zero_mem_strictTransformSet, Subalgebra.zero_mem _⟩
    | add x y _ _ h1 h2 =>
      have e1 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).1 h1; have e2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).1 h2
      exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.add_mem_strictTransformSet hf e1.1 e2.1, Subalgebra.add_mem _ e1.2 e2.2⟩
    | smul c' x _ h =>
      have e := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).1 h
      exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mul_mem_strictTransformSet c'.2.1 e.1, Subalgebra.mul_mem _ c'.2.2 e.2⟩
  · intro hx
    obtain ⟨hxS, hxW⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff hf).1 hx
    obtain ⟨M, hM, h, hh, he⟩ := hstr hxS
    have hhW : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_weightZero_of_coordinate_mul hDD (he ▸ Subalgebra.pow_mem _ hxW M)
    obtain ⟨z, hzX, N, hzN⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc hnX).1 hh
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.monomialPower_neg_natCast hc] at hzN
    have E : (single n c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c n hc, one_pow]
    have hx0 : h * (single (2 • n - (n D) • (2 • Pi.single D 1)) (c ^ 2 * τD ^ (-(n D)))) ^ N =
        z * single n c ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) ^ N := by
      rw [hpch, hzN]
      linear_combination (z * single n c ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) ^ N) * E
    have hx0X : z * single n c ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) ^ N ∈ X :=
      X.mul_mem (X.mul_mem hzX (X.pow_mem hnX _)) (X.pow_mem htX _)
    have hx0W : z * single n c ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) ^ N ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D :=
      hx0 ▸ Subalgebra.mul_mem _ hhW (Subalgebra.pow_mem _ hpW _)
    have E2 : (single (2 • n - (n D) • (2 • Pi.single D 1)) (c ^ 2 * τD ^ (-(n D))) *
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c ^ 2 * τD ^ (-(n D))) (2 • n - (n D) • (2 • Pi.single D 1)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = 1 := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse _ _ hcc, one_pow]
    have hrepr : h = (z * single n c ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower τD (2 • Pi.single D 1) (-(n D)) ^ N) *
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c ^ 2 * τD ^ (-(n D))) (2 • n - (n D) • (2 • Pi.single D 1)) ^ N := by
      rw [← hx0]
      linear_combination (-h) * E2
    have hh0 : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (c ^ 2 * τD ^ (-(n D))) (2 • n - (n D) • (2 • Pi.single D 1)) := by
      rw [hrepr]
      exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted ⟨hx0X, hx0W⟩) (Subalgebra.pow_mem _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted _)
    exact ⟨⟨x, ⟨hxS.1, hxW⟩⟩, Ideal.subset_span ⟨M, h, hh0, he, hM⟩, rfl⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildDivisorIdeal
