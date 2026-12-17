import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.HomogeneousIdeals
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.RadicalLocalization
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.UniformizerUnits
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.uniformizer_isUnit (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) (hN : IsNoetherianRing W)
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτW : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ W ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ W)
    (Sj : Ideal A) (hAW : ∀ a : A, single 0 (algebraMap A (FractionRing A) a) ∈ W) (hSj : Sj ≠ ⊥)
    (hloc : ∀ (P : Ideal W) [P.IsPrime], ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical W Sj, ∀ q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical W Sj, ∃ s : W, s ∉ P ∧ s * q ∈ Ideal.span {y})
    (C4 : Subalgebra A (FractionRing A))
    (hC4 : (fun x => single 0 x) '' (C4 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) :
    ∀ (q : Ideal C4) [q.IsPrime], ∃ h : C4, h ∉ q ∧ (h : FractionRing A) ≠ 0 ∧
      ∃ (cπ : FractionRing A) (nπ : Fin r → ℤ), cπ ≠ 0 ∧ single nπ cπ ∈ W ∧
        ∃ hπ : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h : FractionRing A) 0,
          Ideal.span {(⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h : FractionRing A) 0)} = _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h : FractionRing A) 0) Sj := by
  intro q hq
  obtain ⟨P, hPp, hqP⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_prime_over W hW C4 hC4 q
  have := hPp
  have hQ0 : ∃ x ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj).radical, x ≠ 0 := by
    obtain ⟨a, haS, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSj
    refine ⟨⟨_, hAW a⟩, Ideal.le_radical (Ideal.subset_span ⟨a, haS, rfl⟩), fun h => ?_⟩
    have h1 : (single 0 (algebraMap A (FractionRing A) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = 0 := congrArg Subtype.val h
    rw [single_eq_zero] at h1
    exact ha0 ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective A (FractionRing A)) a h1)
  have := hN
  obtain ⟨hK, hKW, hKP, hK0, cπ, nπ, hπW, hcπ0, hspan⟩ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.local_generator W hW τ hτ hτW Sj hAW hQ0 P (hloc P)
  have hK4 : (single 0 hK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) :=
    Algebra.mem_inf.2 ⟨hKW, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  rw [← hC4] at hK4
  obtain ⟨z, hz, hze⟩ := hK4
  have hzK : z = hK := single_right_inj.mp hze
  subst hzK
  refine ⟨⟨z, hz⟩, fun hmem => hKP (hqP _ hmem hKW), hK0, cπ, nπ, hcπ0, hπW, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hπW, hspan⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical_localization (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (Sj : Ideal A)
    (hAW : ∀ a : A, single 0 (algebraMap A (FractionRing A) a) ∈ W) (h h' : FractionRing A) (hh : h ≠ 0)
    (hh' : h' ≠ 0) (hhW : single 0 h ∈ W) (hh'W : single 0 h' ∈ W) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
    (hπ : π ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) (hspan : Ideal.span {(⟨π, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0)} = _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) Sj) :
    ∃ hπ' : π ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0, Ideal.span {(⟨π, hπ'⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0)} = _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0) Sj := by
  have hhh : h * h' ≠ 0 := mul_ne_zero hh hh'
  have hhhW : (single 0 (h * h') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ W := by
    have e : (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single 0 h' = single 0 (h * h') := by
      rw [single_mul_single, add_zero]
    rw [← e]; exact W.mul_mem hhW hh'W
  have hinvL : (single 0 (h * h')⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0 := by
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted (R := W) (cπ := h * h') (nπ := 0)
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero] at h1
  have hWL : W ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted
  have e1 : (single 0 h⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 h' * single 0 (h * h')⁻¹ := by
    rw [single_mul_single, add_zero]; congr 1; field_simp
  have e2 : (single 0 h'⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 h * single 0 (h * h')⁻¹ := by
    rw [single_mul_single, add_zero]; congr 1; field_simp
  have hRL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0 := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hWL hx) ?_)
    rintro _ rfl
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, e1]
    exact Subalgebra.mul_mem _ (hWL hh'W) hinvL
  have hcinv : (single 0 h'⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0 := by
    rw [e2]; exact Subalgebra.mul_mem _ (hWL hhW) hinvL
  have hhinvR : (single 0 h⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0 := by
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted (R := W) (cπ := h) (nπ := 0)
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero] at h1
  have hrep : ∀ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0, ∃ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0, ∃ N : ℕ, y = x * single 0 h'⁻¹ ^ N := fun y hy => by
    obtain ⟨x, hx, N, rfl⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hhh hhhW).1 hy
    refine ⟨x * single 0 h⁻¹ ^ N, Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hx) (Subalgebra.pow_mem _ hhinvR N),
      N, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, smul_zero, zpow_neg, zpow_natCast, mul_assoc, ← mul_pow, single_mul_single, add_zero,
      single_pow, smul_zero, ← mul_inv, inv_pow]
  have hπQ : (⟨π, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) Sj).radical := by
    have h1 : (⟨π, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) ∈ Ideal.span {(⟨π, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0)} := Ideal.subset_span rfl
    rw [hspan] at h1; exact h1
  have hQ : ∀ t ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) Sj).radical, ∃ ℓ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W (h * h') 0, (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = π * ℓ := by
    intro t ht
    have h1 : t ∈ Ideal.span {(⟨π, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0)} := by rw [hspan]; exact ht
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
    refine ⟨a, hRL a.2, ?_⟩
    rw [← ha, Subalgebra.coe_mul, mul_comm]
  exact ⟨hRL hπ, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal_localization Sj (fun a => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (hAW a)) hh' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hh'W) hRL hcinv
    hrep hπ hπQ hQ⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.UniformizerUnits
