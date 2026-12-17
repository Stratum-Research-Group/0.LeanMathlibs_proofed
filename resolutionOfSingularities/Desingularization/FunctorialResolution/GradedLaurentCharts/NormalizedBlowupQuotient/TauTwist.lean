import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single (m : Fin r → ℤ) (a : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  intro n hn
  simp only [coeff_single, Finset.mem_coe] at hn
  exact Set.mem_singleton_iff.2 (Finset.mem_singleton.1 (Finsupp.support_single_subset hn))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.component_homogeneous {g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g m) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component g n = if n = m then g else 0 := by
  split_ifs with h
  · subst h; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous g n hg).symm
  · have : g.coeff n = 0 := by
      by_contra hne
      exact h (hg (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne)))
    simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, this]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_zero_of_mem_constants {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x 0 := by
  intro n hn
  have hD : ∀ D, n D = 0 := by
    intro D
    have hxD : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra at hx
      exact Algebra.mem_iInf.mp hx D
    obtain ⟨g, rfl⟩ := hxD
    classical
    simp only [Finset.mem_coe] at hn
    have hn' := Finsupp.mapDomain_support hn
    simp only [Finset.mem_image] at hn'
    obtain ⟨a, -, rfl⟩ := hn'
    exact a.2
  exact funext hD

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants (a : K) : (single 0 a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra
  rw [Algebra.mem_iInf]
  intro D
  exact ⟨single (0 : (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) D).ker) a, by simp⟩

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (τ : Fin r → K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (-(2 • n)) (∏ D, τ D ^ (-(n D)))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero (τ : Fin r → K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ 0 = 1 := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, one_def]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (m n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (m + n) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
  rw [single_mul_single, ← Finset.prod_mul_distrib]
  congr 1
  · rw [smul_add, neg_add]
  · refine Finset.prod_congr rfl (fun D _ => ?_)
    rw [Pi.add_apply, neg_add, zpow_add₀ (hτ D)]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hτR : ∀ D, AddMonoidAlgebra.single (2 • Pi.single D (1 : ℤ)) (τ D) ∈ R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n ∈ R := by
  classical
  have h1 : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (Pi.single D 1) ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-Pi.single D 1) ∈ R := by
    intro D
    have e1 : (∏ D', τ D' ^ (-((Pi.single D (1 : ℤ) : Fin r → ℤ) D'))) = (τ D)⁻¹ := by
      rw [Finset.prod_eq_single D]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have e2 : (∏ D', τ D' ^ (-((-Pi.single D (1 : ℤ) : Fin r → ℤ) D'))) = τ D := by
      rw [Finset.prod_eq_single D]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    constructor
    · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist; rw [e1]; exact (hτR D).2
    · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist; rw [e2, smul_neg, neg_neg]; exact (hτR D).1
  have hz : ∀ (v : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ v ∈ R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-v) ∈ R → ∀ z : ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (z • v) ∈ R := by
    intro v hv hv' z
    induction z using Int.induction_on with
    | zero => rw [zero_smul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero]; exact R.one_mem
    | succ i ih => rw [add_smul, one_smul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]; exact R.mul_mem ih hv
    | pred i ih => rw [sub_smul, one_smul, sub_eq_add_neg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]; exact R.mul_mem ih hv'
  have hsum : n = ∑ D, n D • (Pi.single D (1 : ℤ) : Fin r → ℤ) := by
    ext D; simp [Finset.sum_apply, Pi.single_apply]
  have hprod : ∀ (s : Finset (Fin r)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (∑ D ∈ s, n D • (Pi.single D (1 : ℤ) : Fin r → ℤ)) ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero]; exact R.one_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]
      exact R.mul_mem (hz _ (h1 a).1 (h1 a).2 _) ih
  rw [hsum]; exact hprod _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist (τ : Fin r → K) (n : Fin r → ℤ) (a : K) :
    (single n a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n = single 0 (a ^ 2 * ∏ D, τ D ^ (-(n D))) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
  rw [single_pow, single_mul_single, add_neg_cancel]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_mul_monomialInverse (a b : K) (m n : Fin r → ℤ) :
    (single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse b n = single (m - n) (a * b⁻¹) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse; rw [single_mul_single, sub_eq_add_neg]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.squareNorm_mul_inverse_eq {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) {a b : K} (hb : b ≠ 0) (m n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ a m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (b ^ 2 * ∏ D : Fin r, τ D ^ (-(n D))) 0 =
      (single m a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse b n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (m - n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_mul_monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [neg_zero, single_mul_single, add_zero]
  congr 1
  have hp : ∀ D ∈ (Finset.univ : Finset (Fin r)), τ D ^ (-((m - n) D)) = τ D ^ (-(m D)) * (τ D ^ (-(n D)))⁻¹ := by
    intro D _
    rw [← zpow_neg, ← zpow_add₀ (hτ D), Pi.sub_apply]; congr 1; ring
  rw [Finset.prod_congr rfl hp, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hne : (∏ D, τ D ^ (-(n D))) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun D _ => zpow_ne_zero _ (hτ D))
  field_simp

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
