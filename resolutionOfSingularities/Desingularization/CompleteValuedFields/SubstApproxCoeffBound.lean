import Desingularization.CompleteValuedFields.WeightedCoeffBound

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

lemma le_of_forall_one_lt_le_pow_mul {a b : ℝ} {k : ℕ} (hb : 0 ≤ b) (h : ∀ s : ℝ, 1 < s → a ≤ s ^ k * b) :
    a ≤ b := by
  by_contra hab
  push Not at hab
  have ht : Filter.Tendsto (fun s : ℝ => s ^ k * b) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 ^ k * b)) :=
    ((continuous_pow k).mul continuous_const).continuousWithinAt.tendsto
  rw [one_pow, one_mul] at ht
  obtain ⟨s, hs1, hs2⟩ := ((ht.eventually (gt_mem_nhds hab)).and self_mem_nhdsWithin).exists
  exact absurd (h s hs2) (not_le.2 hs1)

variable {K : Type u} [Field K] {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

lemma isInBox_degree_add_one (p : ℕ) (hp : 2 ≤ p) (J : Fin n →₀ ℕ) : IsInBox p (J.degree + 1) J := by
  classical
  intro i
  have h1 : J i ≤ J.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : J.degree + 1 < p ^ (J.degree + 1) := Nat.lt_pow_self (by omega)
  omega

lemma constantCoeff_subst_of_constantCoeff_eq_zero {D : Fin n → MvPowerSeries (Fin n) P} (hD0 : ∀ i, constantCoeff (D i) = 0)
    (f : MvPowerSeries (Fin n) P) : constantCoeff (subst D f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_eq_zero hD0), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [finsupp_prod_pow_eq_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, hD0 i, zero_pow hi]),
      smul_zero]

lemma subst_sum_smul {D : Fin n → MvPowerSeries (Fin n) P} (hD0 : ∀ i, constantCoeff (D i) = 0)
    {r : ℕ} (a : Fin r → P) (f : Fin r → MvPowerSeries (Fin n) P) :
    subst D (∑ t, a t • f t) = ∑ t, a t • subst D (f t) := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_eq_zero hD0), map_sum]
  simp only [map_smul, substAlgHom_apply]

theorem norm_coeff_le_valuation_of_subst_approx {p : ℕ} [Fact p.Prime] [CharP P p] (v : Valuation K ℝ≥0)
    (Φ : K → MvPowerSeries (Fin n) P)
    (hgen : ∀ (N : ℕ) (m : Fin n) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P),
      (∀ s, ‖a s‖ * v (h s) ≤ c) ∧ CoeffEqOnBox p N (X m) (∑ s, a s • Φ (h s)))
    (hcomp : ∀ c : ℝ, 1 < c → ∃ (Θ : K → MvPowerSeries (Fin n) P) (D : Fin n → MvPowerSeries (Fin n) P),
      (∀ i, constantCoeff (D i) = 0) ∧ (∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1) ∧
      (∀ g J, ‖coeff J (Θ g)‖ ≤ c ^ J.degree * v g) ∧ ∀ g, Φ g = subst D (Θ g)) :
    ∀ g J, ‖coeff J (Φ g)‖ ≤ v g := by
  classical
  intro g J
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine le_of_forall_one_lt_le_pow_mul (k := 4 * J.degree) (NNReal.coe_nonneg _) fun s hs => ?_
  obtain ⟨Θ, D, hD0, hDl, hΘ, hΦ⟩ := hcomp s hs
  set N := J.degree + 1
  have hJN : IsInBox p N J := isInBox_degree_add_one p hp2 J
  have hs0 : 0 < s := by linarith
  set β : ℝ := s * s
  have hβ : 1 ≤ β := by nlinarith
  have hF : ∀ m, ∃ F : MvPowerSeries (Fin n) P, constantCoeff F = 0 ∧
      (∀ J', J' ≠ 0 → ‖coeff J' F‖ ≤ β ^ J'.degree) ∧ CoeffEqOnBox p N (X m) (subst D F) := by
    intro m
    obtain ⟨r, h, a, hcost, hX⟩ := hgen N m s hs
    have hsub : subst D (∑ t, a t • Θ (h t)) = ∑ t, a t • Φ (h t) := by
      rw [subst_sum_smul hD0]; simp only [hΦ]
    refine ⟨∑ t, a t • Θ (h t), ?_, ?_, by rw [hsub]; exact hX⟩
    · have h0 := hX 0 (fun i => by simp; positivity)
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_X,
        ← hsub, constantCoeff_subst_of_constantCoeff_eq_zero hD0] at h0
      exact h0.symm
    · intro J' hJ'
      have hd : 1 ≤ J'.degree := by
        by_contra h; exact hJ' ((Finsupp.degree_eq_zero_iff J').1 (by omega))
      rw [map_sum]
      refine norm_sum_le_of_forall_norm_le _ _ (by positivity) fun t _ => ?_
      rw [coeff_smul, norm_mul]
      calc ‖a t‖ * ‖coeff J' (Θ (h t))‖ ≤ ‖a t‖ * (s ^ J'.degree * v (h t)) :=
            mul_le_mul_of_nonneg_left (hΘ _ _) (norm_nonneg _)
        _ = s ^ J'.degree * (‖a t‖ * v (h t)) := by ring
        _ ≤ s ^ J'.degree * s := mul_le_mul_of_nonneg_left (hcost t) (by positivity)
        _ ≤ β ^ J'.degree := by
            rw [show β ^ J'.degree = s ^ J'.degree * s ^ J'.degree by simp [β, mul_pow]]
            exact mul_le_mul_of_nonneg_left (le_self_pow₀ hs.le (by omega)) (by positivity)
  choose F hF0 hFb hFX using hF
  have hbd := norm_coeff_inverse_le_of_coeffEqOnBox_subst (p := p) (by omega) F D hF0 hD0 hβ hFb hDl hFX
  set α : ℝ := (β ^ 2)⁻¹
  have hWeightedCoeffBound : ∀ i, HasWeightedCoeffBound (D i) α (β ^ 2) J := by
    intro i K' hK'
    have := hbd K' (hJN.of_le hK') i
    rw [show α * (β ^ 2) ^ K'.degree = (β ^ 2) ^ K'.degree / β ^ 2 by simp [α, div_eq_inv_mul],
      le_div_iff₀ (by positivity)]
    exact this
  rw [hΦ, coeff_subst (hasSubst_of_constantCoeff_eq_zero hD0)]
  refine norm_finsum_le_of_forall_norm_le _ (by positivity) fun I => ?_
  rw [finsupp_prod_pow_eq_prod, smul_eq_mul, norm_mul]
  have hP := HasWeightedCoeffBound.prod Finset.univ (fun _ => pow_nonneg (by positivity : (0:ℝ) ≤ α) _) (by positivity)
    (fun i _ => HasWeightedCoeffBound.pow (by positivity) (by positivity) (hWeightedCoeffBound i) (I i)) J le_rfl
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at hP
  calc ‖coeff I (Θ g)‖ * ‖coeff J (∏ i, D i ^ I i)‖
      ≤ (s ^ I.degree * v g) * (α ^ I.degree * (β ^ 2) ^ J.degree) :=
        mul_le_mul (hΘ g I) hP (norm_nonneg _) (by positivity)
    _ = (s * α) ^ I.degree * ((β ^ 2) ^ J.degree * v g) := by ring
    _ ≤ 1 * ((β ^ 2) ^ J.degree * v g) := by
        refine mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) ?_) (by positivity)
        simp only [α, β]
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) hs.le 3]
    _ = s ^ (4 * J.degree) * v g := by
        simp only [β, one_mul]; rw [← pow_mul]; ring_nf

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
