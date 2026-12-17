import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.Local.Derivations.TaylorMapAdicApproximation

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

theorem mvPowerSeries_coeff_eq_zero_of_mem_span_X_pow {σ R : Type*} [CommRing R] (n : ℕ) {φ : MvPowerSeries σ R}
    (hφ : φ ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ n) (m : σ →₀ ℕ)
    (hm : m.degree < n) : coeff m φ = 0 := by
  classical
  induction n generalizing φ m with
  | zero => exact absurd hm (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ] at hφ
    refine Submodule.mul_induction_on (C := fun φ => ∀ m : σ →₀ ℕ, m.degree < n + 1 →
      coeff m φ = 0) hφ ?_ ?_ m hm
    · intro a ha b hb m hm
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hp, map_add]
      by_cases h2 : p.2 = 0
      · have hb0 : constantCoeff b = 0 := by
          have hle : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤
              RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
            rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
          exact hle hb
        rw [h2, coeff_zero_eq_constantCoeff_apply, hb0, MulZeroClass.mul_zero]
      · have : 1 ≤ p.2.degree := by
          rw [Nat.one_le_iff_ne_zero]; intro h0
          exact h2 ((Finsupp.degree_eq_zero_iff _).mp h0)
        rw [ih ha p.1 (by omega), MulZeroClass.zero_mul]
    · intro a b ha hb m hm
      rw [map_add, ha m hm, hb m hm, add_zero]

theorem mem_of_forall_mem_sup_pow_of_isLocalRing {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M I : Ideal R)
    (hM : M ≠ ⊤) {h : R} (hh : ∀ n, h ∈ I ⊔ M ^ n) : h ∈ I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I) M hM
  have hmem : Ideal.Quotient.mk I h ∈ (⨅ i, M ^ i • ⊤ : Submodule R (R ⧸ I)) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hh n)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
    have : Ideal.Quotient.mk I b = b • Ideal.Quotient.mk I 1 := by
      rw [Algebra.smul_def, map_one, _root_.mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T} (H : c.PowerSeriesEmbeddingHypotheses)
include H

theorem iota_regularParameter (e : RegularParameterIndex F T) : chartRingToPowerSeries H (regularParameter e) = X e := by
  rw [← polyEvalInChartRing_X H, chartRingToPowerSeries_polyEvalInChartRing, MvPolynomial.coe_X]

theorem map_iota_regularParameterIdeal_pow_le (n : ℕ) : Ideal.map (chartRingToPowerSeries H) (regularParameterIdeal c ^ n) ≤
    Ideal.span (Set.range (X : RegularParameterIndex F T → c.PowerSeriesRing)) ^ n := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [regularParameterIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨e, (iota_regularParameter H e).symm⟩

theorem coeff_iota_eq_zero_of_mem_regularParameterIdeal_pow {n : ℕ} {h : c.stageRing T.numBlocks} (hh : h ∈ regularParameterIdeal c ^ n) (m : RegularParameterIndex F T →₀ ℕ)
    (hm : m.degree < n) : coeff m (chartRingToPowerSeries H h) = 0 :=
  mvPowerSeries_coeff_eq_zero_of_mem_span_X_pow n (map_iota_regularParameterIdeal_pow_le H n (Ideal.mem_map_of_mem _ hh)) m hm

theorem exists_sub_polyEvalInChartRing_mem_regularParameterIdeal (h : c.stageRing T.numBlocks) : ∃ Q : MvPolynomial (RegularParameterIndex F T) c.residueField, h - polyEvalInChartRing H Q ∈ regularParameterIdeal c := by
  obtain ⟨a, ha, hlt⟩ := R_exists_kap_norm_sub_lt_one H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl h h.2
  refine ⟨MvPolynomial.C ⟨a, ha⟩, (norm_lt_one_iff_mem_regularParameterIdeal H _).1 ?_⟩
  rw [Subalgebra.coe_sub, polyEvalInChartRing_C H]
  exact hlt

theorem exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_sq {b : c.stageRing T.numBlocks} (hb : b ∈ regularParameterIdeal c) :
    ∃ Q : MvPolynomial (RegularParameterIndex F T) c.residueField, b - polyEvalInChartRing H Q ∈ regularParameterIdeal c ^ 2 ∧ polyEvalInChartRing H Q ∈ regularParameterIdeal c := by
  classical
  obtain ⟨f, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
  choose Q hQ using fun e => exists_sub_polyEvalInChartRing_mem_regularParameterIdeal H (f e)
  refine ⟨∑ e, Q e * MvPolynomial.X e, ?_, ?_⟩
  · rw [polyEvalInChartRing_sum, ← Finset.sum_sub_distrib, pow_two]
    refine Ideal.sum_mem _ fun e _ => ?_
    rw [polyEvalInChartRing_mul, polyEvalInChartRing_X, ← sub_mul]
    exact Ideal.mul_mem_mul (hQ e) (regularParameter_mem_regularParameterIdeal e)
  · rw [polyEvalInChartRing_sum]
    exact Ideal.sum_mem _ fun e _ => by
      rw [polyEvalInChartRing_mul, polyEvalInChartRing_X]; exact Ideal.mul_mem_left _ _ (regularParameter_mem_regularParameterIdeal e)

theorem exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow_succ (n : ℕ) : ∀ w ∈ regularParameterIdeal c ^ n, ∃ Q : MvPolynomial (RegularParameterIndex F T) c.residueField,
    w - polyEvalInChartRing H Q ∈ regularParameterIdeal c ^ (n + 1) := by
  induction n with
  | zero => intro w _; simpa using exists_sub_polyEvalInChartRing_mem_regularParameterIdeal H w
  | succ n ih =>
    intro w hw
    rw [pow_succ] at hw
    refine Submodule.mul_induction_on (C := fun w => ∃ Q : MvPolynomial (RegularParameterIndex F T) c.residueField,
      w - polyEvalInChartRing H Q ∈ regularParameterIdeal c ^ (n + 1 + 1)) hw ?_ ?_
    · intro a ha b hb
      obtain ⟨Qa, hQa⟩ := ih a ha
      obtain ⟨Qb, hQb, hB⟩ := exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_sq H hb
      refine ⟨Qa * Qb, ?_⟩
      rw [polyEvalInChartRing_mul]
      have hA : polyEvalInChartRing H Qa ∈ regularParameterIdeal c ^ n := by
        have : polyEvalInChartRing H Qa = a - (a - polyEvalInChartRing H Qa) := by ring
        rw [this]; exact Ideal.sub_mem _ ha (Ideal.pow_le_pow_right (Nat.le_succ n) hQa)
      have e : a * b - polyEvalInChartRing H Qa * polyEvalInChartRing H Qb = (a - polyEvalInChartRing H Qa) * (b - polyEvalInChartRing H Qb) +
          (a - polyEvalInChartRing H Qa) * polyEvalInChartRing H Qb + polyEvalInChartRing H Qa * (b - polyEvalInChartRing H Qb) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · have := Ideal.mul_mem_mul hQa hQb
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
      · have := Ideal.mul_mem_mul hQa hB
        rwa [← pow_succ] at this
      · have := Ideal.mul_mem_mul hA hQb
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
    · intro x y hx hy
      obtain ⟨Qx, hQx⟩ := hx
      obtain ⟨Qy, hQy⟩ := hy
      refine ⟨Qx + Qy, ?_⟩
      rw [polyEvalInChartRing_add]
      have : x + y - (polyEvalInChartRing H Qx + polyEvalInChartRing H Qy) = (x - polyEvalInChartRing H Qx) + (y - polyEvalInChartRing H Qy) := by ring
      rw [this]; exact Ideal.add_mem _ hQx hQy

theorem exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow (n : ℕ) (h : c.stageRing T.numBlocks) : ∃ Q : MvPolynomial (RegularParameterIndex F T) c.residueField, h - polyEvalInChartRing H Q ∈ regularParameterIdeal c ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨Q', hQ'⟩ := exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow_succ H n _ hQ
    refine ⟨Q + Q', ?_⟩
    rw [polyEvalInChartRing_add, ← sub_sub]; exact hQ'

theorem mem_of_forall_mem_sup_regularParameterIdeal_pow (I : Ideal (c.stageRing T.numBlocks)) {h : c.stageRing T.numBlocks}
    (hh : ∀ n, h ∈ I ⊔ regularParameterIdeal c ^ n) : h ∈ I := by
  have := R_isNoetherianRing H.chartRingsRegularHenselisation H.isTower H.isChart (le_refl T.numBlocks)
  have := R_isLocalRing H.chartRingsRegularHenselisation H.isTower H.isChart (le_refl T.numBlocks)
  exact mem_of_forall_mem_sup_pow_of_isLocalRing (regularParameterIdeal c) I (regularParameterIdeal_ne_top H) hh

theorem mem_span_polyEvalInChartRing_monomial_of_iota_coeff_eq_zero (b : RegularParameterIndex F T →₀ ℕ) {g : c.stageRing T.numBlocks}
    (hg : ∀ m, ¬ b ≤ m → coeff m (chartRingToPowerSeries H g) = 0) :
    g ∈ Ideal.span {polyEvalInChartRing H (MvPolynomial.monomial b 1)} := by
  classical
  refine mem_of_forall_mem_sup_regularParameterIdeal_pow H _ fun n => ?_
  obtain ⟨Q, hQ⟩ := exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow H n g
  have hg' : g = (g - polyEvalInChartRing H Q) + polyEvalInChartRing H Q := by ring
  rw [hg']
  refine Ideal.add_mem _ (Ideal.mem_sup_right hQ) ?_
  conv => rhs; rw [Q.as_sum]
  rw [polyEvalInChartRing_sum]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_cases hbm : b ≤ m
  · refine Ideal.mem_sup_left ?_
    have : MvPolynomial.monomial m (MvPolynomial.coeff m Q) =
        MvPolynomial.monomial b 1 * MvPolynomial.monomial (m - b) (MvPolynomial.coeff m Q) := by
      rw [MvPolynomial.monomial_mul, _root_.one_mul, add_tsub_cancel_of_le hbm]
    rw [this, polyEvalInChartRing_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · by_cases hdeg : m.degree < n
    · have h1 : coeff m (chartRingToPowerSeries H (g - polyEvalInChartRing H Q)) = 0 := coeff_iota_eq_zero_of_mem_regularParameterIdeal_pow H hQ m hdeg
      rw [map_sub, chartRingToPowerSeries_polyEvalInChartRing, map_sub, hg m hbm, zero_sub, neg_eq_zero,
        MvPolynomial.coeff_coe] at h1
      rw [h1, map_zero, show polyEvalInChartRing H 0 = 0 from Subtype.ext (map_zero _)]
      exact zero_mem _
    · exact Ideal.mem_sup_right (Ideal.pow_le_pow_right (not_lt.1 hdeg) (polyEvalInChartRing_monomial_mem_regularParameterIdeal_pow H m _))

end TowerChart

end Foliation.Curves.Local.Derivations
