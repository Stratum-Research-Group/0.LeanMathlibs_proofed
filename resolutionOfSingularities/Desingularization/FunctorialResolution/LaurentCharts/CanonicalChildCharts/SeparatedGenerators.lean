import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.MonomialInverses
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.SeparatedGenerators
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct (τ : Fin r → K) (f : Fin r → ℤ) : K := ∏ D : Fin r, τ D ^ (f D)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_add {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (f g : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ (f + g) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ f * _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ g := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun D _ => by rw [Pi.add_apply, zpow_add₀ (hτ D)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_neg {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (f : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ (-f) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ f)⁻¹ := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun D _ => by rw [Pi.neg_apply, zpow_neg]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_sub {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (f g : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ (f - g) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ f * (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ g)⁻¹ := by
  rw [sub_eq_add_neg, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_add hτ, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_neg hτ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_nsmul {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (n : ℕ) (f : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ (n • f) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ f) ^ n := by
  induction n with
  | zero => unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct; simp
  | succ n ih => rw [succ_nsmul, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_add hτ, ih, pow_succ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_ne_zero {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (f : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ f ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hτ D)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.prod_zpow_neg_eq_weightProduct (τ : Fin r → K) (f : Fin r → ℤ) : ∏ D : Fin r, τ D ^ (-(f D)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct τ (-f) := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.quotient_inv_eq {c1 a1 a2 : K} (τ₁ τ₂ : Fin r → K) (h₁ : ∀ D, τ₁ D ≠ 0) (h₂ : ∀ D, τ₂ D ≠ 0)
    (hc1 : c1 ≠ 0) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (m1 μ1 μ2 : Fin r → ℤ) (n₀ : ℕ) :
    ((c1 ^ (n₀ + 1) * a2 * a1⁻¹) ^ 2 * ∏ D : Fin r, τ₁ D ^ (-((((n₀ + 1) • m1 + μ2 - μ1) : Fin r → ℤ) D)))⁻¹ =
      (c1⁻¹ ^ 2 * ∏ D : Fin r, τ₁ D ^ (-((-m1) D))) ^ (n₀ + 1) *
        ((∏ D : Fin r, τ₁ D ^ (-((-μ2) D))) * ∏ D : Fin r, τ₂ D ^ (-(μ2 D))) *
        ((a1 ^ 2 * ∏ D : Fin r, τ₁ D ^ (-(μ1 D))) * (a2 ^ 2 * ∏ D : Fin r, τ₂ D ^ (-(μ2 D)))⁻¹) := by
  simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.prod_zpow_neg_eq_weightProduct, neg_neg, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_sub h₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_add h₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_neg h₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_neg h₂, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_nsmul h₁, inv_pow]
  have e1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_ne_zero h₁ m1
  have e2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_ne_zero h₁ μ1
  have e3 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_ne_zero h₁ μ2
  have e4 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.weightProduct_ne_zero h₂ μ2
  field_simp
  rw [div_pow]
  field_simp
  ring

variable {Y Y' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.tauMonomial_mul_neg {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (m : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m) = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
  rw [single_mul_single]
  have e : (∏ D : Fin r, τ D ^ (-(m D))) * ∏ D : Fin r, τ D ^ (-((-m) D)) = 1 := by
    rw [mul_comm]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_mul (fun D => Or.inl (hτ D))
  rw [e]
  simp only [smul_neg, neg_neg, neg_add_cancel]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.separated_generators {TY TY' T : Subalgebra k K} (τ : Fin r → K) (hτ : ∀ D, τ D ≠ 0)
    (htp : ∀ n, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {c : K} {m : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ Y)
    (hS' : Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y') = Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}))
    (hZ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (TY : Set K))
    (hZ' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart Y' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (TY' : Set K))
    (hTY : TY ≤ T) (hT : T ≤ Algebra.adjoin k ((TY : Set K) ∪ TY'))
    (hQ : (c ^ 2 * ∏ D : Fin r, τ D ^ (-(m D)))⁻¹ ∈ T) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y')) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) =
      (fun x => single 0 x) '' (T : Set K) := by
  set Q : K := c ^ 2 * ∏ D : Fin r, τ D ^ (-(m D)) with hQd
  have hQ0 : Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hτ D))
  have eq : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single m c ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
    rw [single_pow, single_mul_single]
    congr 1
    simp
  have hQY : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y := by
    rw [eq]
    exact Y.mul_mem (Y.pow_mem hm 2) (htp m)
  have us : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hc m
  have uq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 * (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hQ0 0
  have up := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.tauMonomial_mul_neg hτ m
  have hL : Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y Q 0 := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (fun y hy => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hy) ?_)
      rw [Set.singleton_subset_iff]
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m = single m c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m := by
        linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m)) * uq + (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0) * eq +
          (single m c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m) * us
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hm) (Algebra.subset_adjoin (Or.inr rfl)))
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (htp m))
    · refine Algebra.adjoin_le (Set.union_subset (fun y hy => Algebra.subset_adjoin (Or.inl hy)) ?_)
      rw [Set.singleton_subset_iff]
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m) := by
        linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m * single m c + 1) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m)))) * us +
          (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0)) * up + (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m)) * uq +
          (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0)) * eq
      rw [e]
      have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) :=
        Algebra.subset_adjoin (Set.mem_union_right _ rfl)
      have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m) ∈ Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) :=
        Algebra.subset_adjoin (Set.mem_union_left _ (htp _))
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
  rw [hS', hL]
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, N, rfl⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.exists_eq_mul_of_mem_monomialInverted hQ0 hQY hy.1 hy.2
    have hz' : z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := hz
    rw [hZ] at hz'
    obtain ⟨z₀, hz₀, rfl⟩ := hz'
    refine ⟨z₀ * Q ^ (-(N : ℤ)), T.mul_mem (hTY hz₀) ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact T.pow_mem hQ N
    · show (single 0 (z₀ * Q ^ (-(N : ℤ))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 z₀ * single 0 (Q ^ (-(N : ℤ)))
      rw [single_mul_single, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants x⟩
    rw [← hL, ← hS']
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_of_mem_adjoin (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_of_mem_constants hZ hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_of_mem_constants hZ' hx))) (hT hx)

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.SeparatedGenerators
