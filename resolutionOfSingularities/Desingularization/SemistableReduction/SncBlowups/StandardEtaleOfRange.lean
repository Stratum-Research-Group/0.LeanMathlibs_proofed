import Desingularization.SemistableReduction.SncBlowups.ComposedExpansions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isStandardEtale_of_range_eq {ι ι' : Type} {x : ι → K} {x' : ι' → K} {A : Subalgebra k K} {h : K}
    (hr : Set.range x = Set.range x') (hs : IsStandardEtale x A h) : IsStandardEtale x' A h := by
  obtain ⟨θ, g, hg, hc, hθ, hθA, hx, hh, hh', hf⟩ := hs
  refine ⟨θ, g, hg, fun i => by rw [← hr]; exact hc i, hθ, hθA, fun i => ?_, hh, by rw [← hr]; exact hh',
    fun f hf' => by rw [← hr]; exact hf f hf'⟩
  obtain ⟨j, hj⟩ : x' i ∈ Set.range x := by rw [hr]; exact Set.mem_range_self i
  rw [← hj]
  exact hx j

theorem eval_mem_of_forall_coeff_mem {D : Subalgebra k K} {g : Polynomial K} (hg : ∀ i, g.coeff i ∈ D) {θ : K} (hθ : θ ∈ D) :
    g.eval θ ∈ D := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hg i) (pow_mem hθ i)

theorem exists_pow_isStandardEtale_of_le {ι : Type} {x : ι → K} {A' Am : Subalgebra k K} {h0 b f0 : K} (hs : IsStandardEtale x A' h0)
    (hle : A' ≤ Am) (hb : b ∈ A') (hb0 : b ≠ 0) (hf0 : f0 ∈ A') (hf00 : f0 ≠ 0)
    (hden : ∀ f ∈ Am, ∃ t : ℕ, f * b ^ t ∈ A') :
    ∃ n : ℕ, IsStandardEtale x Am (h0 * (h0 ^ n * b) * (h0 ^ n * f0)) := by
  obtain ⟨θ, g, hg, hc, hθ, hθA, hx, hh, ⟨h', hh'D, hh'⟩, hf⟩ := hs
  set D := Algebra.adjoin k (insert θ (Set.range x)) with hD
  have hθD : θ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hcD : ∀ i, g.coeff i ∈ D := fun i => Algebra.adjoin_mono (Set.subset_insert _ _) (hc i)
  have hdD : (Polynomial.derivative g).eval θ ∈ D := eval_mem_of_forall_coeff_mem (fun i => by
    rw [Polynomial.coeff_derivative]
    exact mul_mem (hcD _) (add_mem (natCast_mem D i) (one_mem D))) hθD
  have h0D : h0 ∈ D := by rw [hh']; exact mul_mem hh'D hdD
  obtain ⟨n1, hn1⟩ := hf b hb
  obtain ⟨n2, hn2⟩ := hf f0 hf0
  have hbD : h0 ^ (n1 + n2) * b ∈ D := by
    rw [show h0 ^ (n1 + n2) * b = h0 ^ n2 * (h0 ^ n1 * b) by ring]
    exact mul_mem (pow_mem h0D _) hn1
  have hfD : h0 ^ (n1 + n2) * f0 ∈ D := by
    rw [show h0 ^ (n1 + n2) * f0 = h0 ^ n1 * (h0 ^ n2 * f0) by ring]
    exact mul_mem (pow_mem h0D _) hn2
  refine ⟨n1 + n2, θ, g, hg, hc, hθ, hle hθA, fun i => hle (hx i),
    mul_ne_zero (mul_ne_zero hh (mul_ne_zero (pow_ne_zero _ hh) hb0)) (mul_ne_zero (pow_ne_zero _ hh) hf00),
    ⟨h' * (h0 ^ (n1 + n2) * b) * (h0 ^ (n1 + n2) * f0), mul_mem (mul_mem hh'D hbD) hfD,
      by linear_combination (h0 ^ (n1 + n2) * b) * (h0 ^ (n1 + n2) * f0) * hh'⟩, fun f hf' => ?_⟩
  obtain ⟨t, ht⟩ := hden f hf'
  obtain ⟨N1, hN1⟩ := hf _ ht
  refine ⟨t + N1, ?_⟩
  set n := n1 + n2
  have e : (h0 * (h0 ^ n * b) * (h0 ^ n * f0)) ^ (t + N1) * f =
      h0 ^ t * h0 ^ (n * t) * (h0 ^ n * b) ^ N1 * (h0 ^ n * f0) ^ (t + N1) * (h0 ^ N1 * (f * b ^ t)) := by ring
  rw [e]
  exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem h0D _) (pow_mem h0D _)) (pow_mem hbD _)) (pow_mem hfD _)) hN1

theorem apply_le_one_of_isIntegral (hB : SubalgebraSpectrumProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) {A1 : Subalgebra k K}
    (h1 : ∀ f ∈ A1, η.v f ≤ 1) {f : K} (hf : IsIntegral A1 f) : η.v f ≤ 1 :=
  (hB.normal_val.1 hf) (valuationSubalgebra η hR) (isValuationSubring_of_ring_eq_top hR) (fun g hg => h1 g hg)

theorem dominates_of_hasCenter (hB : SubalgebraSpectrumProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} {A A' R₀ R₀' : Subalgebra k K} (hAA : A ≤ A')
    (hR₀ : R₀ ∈ Desingularization.LogRegularModels.spec A) (hc : η.HasCenter R₀) (hR₀' : R₀' ∈ Desingularization.LogRegularModels.spec A') (hc' : η.HasCenter R₀') : Desingularization.LogRegularModels.Dominates R₀' R₀ := by
  have hl := (hB.spec_iff.1 hR₀).2
  have hl' := (hB.spec_iff.1 hR₀').2
  have hle : R₀ ≤ R₀' := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
    have hv : η.v b = 1 := apply_eq_one_of_isUnitIn hc hbu
    have hbR : b ∈ R₀' := hl'.1 (hAA hb)
    have hbu' : Desingularization.LogRegularModels.IsUnitIn R₀' b := isUnitIn_of_toFun_eq_one hc' hbR hv
    rw [div_eq_mul_inv]
    exact mul_mem (hl'.1 (hAA ha)) hbu'.2.2
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => ?_⟩⟩
  have h1 : η.v f < 1 := (hc.2 f hf.1).2.2 hf.2
  exact ((hc'.2 f (hle hf.1)).2.1 h1) hu

theorem isFamilyAt_of_dominates (hW : CarriedDeformationsSeparablyAlgebraic k) {η : Desingularization.LogRegularModels.SeminormPoint k K} {R R' S : Subalgebra k K} {p : LocalPresentation k K} (hd : Desingularization.LogRegularModels.Dominates R' R)
    (h : IsFamilyAt η R S p) : IsFamilyAt η R' S p :=
  ⟨h.grp, h.T_le, h.fixes_valuation, h.frac, hW.car_mono p.τ hd h.car⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
