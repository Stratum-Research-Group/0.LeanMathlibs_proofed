import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.component_sq_mul_isIntegral_adjoin (t : (Fin r → ℤ) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ht : ∀ m n, t (m + n) = t m * t n)
    (R B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hRB : ∀ x ∈ R, ∀ n, IsIntegral B ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x n) ^ 2 * t n))
    (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hG : ∀ g ∈ G, ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g m ∧ IsIntegral B (g ^ 2 * t m)) :
    ∀ s ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ G), ∀ n, IsIntegral B ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component s n) ^ 2 * t n) := by
  intro s hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    intro n
    rcases hx with hx | hx
    · exact hRB x hx n
    · obtain ⟨m, hm, hint⟩ := hG x hx
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.component_homogeneous hm n]
      split_ifs with h
      · subst h
        exact hint
      · simpa using (isIntegral_zero : IsIntegral B (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  | algebraMap c => exact hRB _ (R.algebraMap_mem c)
  | add x y _ _ hx hy =>
    intro n
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_sq_add_mul (hx n) (hy n)
  | mul x y _ _ hx hy =>
    intro n
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.component_mul]
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_sq_sum_mul _ _ _ (fun m _ => ?_)
    have key : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component y (n - m)) ^ 2 * t n =
        ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x m) ^ 2 * t m) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component y (n - m)) ^ 2 * t (n - m)) := by
      rw [show n = m + (n - m) by abel, ht, add_sub_cancel_left]
      ring
    rw [key]
    exact (hx m).mul (hy (n - m))

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask (P : Fin r → Prop) [DecidablePred P] (n : Fin r → ℤ) : Fin r → ℤ :=
  fun D => if P D then n D else 0

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_add (P : Fin r → Prop) [DecidablePred P] (m n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask P (m + n) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask P m + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask P n := by
  funext D
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask, Pi.add_apply]
  split_ifs <;> simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_zero (P : Fin r → Prop) [DecidablePred P] : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask P (0 : Fin r → ℤ) = 0 := by
  funext D
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask
  split_ifs <;> simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_eq_self (P : Fin r → Prop) [DecidablePred P] {n : Fin r → ℤ} (h : ∀ D, ¬ P D → n D = 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask P n = n := by
  funext D
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask
  split_ifs with hD
  · rfl
  · exact (h D hD).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Fin r → Prop)
    (hτR : ∀ D, P D → AddMonoidAlgebra.single (2 • Pi.single D (1 : ℤ)) (τ D) ∈ R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R) (n : Fin r → ℤ)
    (hn : ∀ D, ¬ P D → n D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n ∈ R := by
  classical
  have h1 : ∀ D, P D → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (Pi.single D 1) ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-Pi.single D 1) ∈ R := by
    intro D hD
    have e1 : (∏ D', τ D' ^ (-((Pi.single D (1 : ℤ) : Fin r → ℤ) D'))) = (τ D)⁻¹ := by
      rw [Finset.prod_eq_single D]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have e2 : (∏ D', τ D' ^ (-((-Pi.single D (1 : ℤ) : Fin r → ℤ) D'))) = τ D := by
      rw [Finset.prod_eq_single D]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    constructor
    · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
      rw [e1]
      exact (hτR D hD).2
    · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
      rw [e2, smul_neg, neg_neg]
      exact (hτR D hD).1
  have hz : ∀ (v : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ v ∈ R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-v) ∈ R → ∀ z : ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (z • v) ∈ R := by
    intro v hv hv' z
    induction z using Int.induction_on with
    | zero =>
      rw [zero_smul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero]
      exact R.one_mem
    | succ i ih =>
      rw [add_smul, one_smul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]
      exact R.mul_mem ih hv
    | pred i ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]
      exact R.mul_mem ih hv'
  have hsum : n = ∑ D, n D • (Pi.single D (1 : ℤ) : Fin r → ℤ) := by
    ext D
    simp [Finset.sum_apply, Pi.single_apply]
  have hprod : ∀ (s : Finset (Fin r)),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (∑ D ∈ s, n D • (Pi.single D (1 : ℤ) : Fin r → ℤ)) ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero]
      exact R.one_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]
      refine R.mul_mem ?_ ih
      by_cases hPa : P a
      · exact hz _ (h1 a hPa).1 (h1 a hPa).2 _
      · rw [hn a hPa, zero_smul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero]
        exact R.one_mem
  rw [hsum]
  exact hprod _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
