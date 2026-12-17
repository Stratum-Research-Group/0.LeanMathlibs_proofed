import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueValuation
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem divisionHypotheses_of_isWeierstrassDivisor (hS : IsConvergentStableFamily v θ ρ A c0) (hDv : IsWeierstrassDivisor v θ ρ A W) : DivisionHypotheses v θ ρ A W := by
  obtain ⟨hWA, ⟨q, hq, hdom⟩, hdiv⟩ := hDv
  refine ⟨hS.pos, hS.const, hS.conv, hS.unit, hWA, ?_, hdiv⟩
  have h1 := hdom 0 hq.ne
  rw [pow_zero, mul_one, hS.const] at h1
  exact lt_of_lt_of_le h1 (gaussNormTerm_le_gaussNorm (f := θ W) (hS.conv W hWA) q)

theorem exists_gaussNorm_eq_familyCoeff_mul_pow (hS : IsConvergentStableFamily v θ ρ A c0) (hDv : IsWeierstrassDivisor v θ ρ A W) :
    ∃ q, 0 < q ∧ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W = v (familyCoeff θ q W) * ρ ^ q := by
  obtain ⟨hWA, ⟨q, hq, hdom⟩, -⟩ := hDv
  refine ⟨q, hq, le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => ?_) (gaussNormTerm_le_gaussNorm (f := θ W) (hS.conv W hWA) q)⟩
  by_cases hm : m = q
  · subst hm; exact le_rfl
  · exact (hdom m hm).le

theorem exists_lt_one_lt_pow {t : ℝ≥0} (ht : t < 1) {q : ℕ} (hq : q ≠ 0) : ∃ lm : ℝ≥0, lm < 1 ∧ t < lm ^ q := by
  set x : ℝ≥0 := (1 + t) / 2
  have htx : t < x := by
    rw [← NNReal.coe_lt_coe]; simp only [x, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 ht; simp only [NNReal.coe_one] at this; linarith
  have hx1 : x < 1 := by
    rw [← NNReal.coe_lt_coe]; simp only [x, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 ht; simp only [NNReal.coe_one] at this; linarith
  refine ⟨x ^ ((q : ℝ)⁻¹), NNReal.rpow_lt_one hx1 (by positivity), ?_⟩
  rw [NNReal.rpow_inv_natCast_pow x hq]; exact htx

theorem exists_radius_le_gaussNorm_mul_le (h : DivisionHypotheses v θ ρ A W) (hS : IsConvergentStableFamily v θ ρ A c0) (hDv : IsWeierstrassDivisor v θ ρ A W) :
    ∃ ρ' ϑ : ℝ≥0, 0 < ρ' ∧ ρ' ≤ ρ ∧ ϑ < 1 ∧ v W < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' W ∧
      ∀ x ∈ A, Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (W * x) ≤ ϑ * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) := by
  obtain ⟨q, hq, hNq⟩ := exists_gaussNorm_eq_familyCoeff_mul_pow hS hDv
  have hNpos : 0 < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := lt_of_le_of_lt zero_le h.Wlt
  set t := v W / Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W with htdef
  have ht : t < 1 := (div_lt_one hNpos).2 h.Wlt
  obtain ⟨lm, hlm1, hlmt⟩ := exists_lt_one_lt_pow ht hq.ne'
  have hlm0 : 0 < lm := by
    rw [pos_iff_ne_zero]; rintro rfl; rw [zero_pow hq.ne'] at hlmt; exact absurd hlmt (not_lt.2 zero_le)
  have hvW : v W = t * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := by rw [htdef, div_mul_cancel₀ _ hNpos.ne']
  have hconv' : ∀ g ∈ A, ConvergesOnClosedBall v (lm * ρ) (θ g) := fun g hg =>
    (h.conv g hg).mono (mul_le_of_le_one_left zero_le hlm1.le)
  have hρ' : 0 < lm * ρ := mul_pos hlm0 h.pos
  refine ⟨lm * ρ, max t lm, hρ', mul_le_of_le_one_left zero_le hlm1.le, max_lt ht hlm1, ?_, ?_⟩
  · calc v W = t * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := hvW
      _ < lm ^ q * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := mul_lt_mul_of_pos_right hlmt hNpos
      _ = v (familyCoeff θ q W) * (lm * ρ) ^ q := by rw [hNq, mul_pow]; ring
      _ ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W := gaussNormTerm_le_gaussNorm (f := θ W) (hconv' W h.WA) q
  · have hW' : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W ≤ max t lm * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := by
      refine gaussNorm_le_of_forall_gaussNormTerm_le fun m => ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [gaussNormTerm_apply_eq, pow_zero, mul_one, h.const, hvW]
        exact mul_le_mul' (le_max_left _ _) le_rfl
      · rw [gaussNormTerm_apply_eq, mul_pow]
        calc v (familyCoeff θ m W) * (lm ^ m * ρ ^ m) = lm ^ m * (v (familyCoeff θ m W) * ρ ^ m) := by ring
          _ ≤ lm * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := mul_le_mul' (pow_le_of_le_one zero_le hlm1.le hm.ne')
              (gaussNormTerm_le_gaussNorm (f := θ W) (h.conv W h.WA) m)
          _ ≤ max t lm * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W := mul_le_mul' (le_max_right _ _) le_rfl
    intro x hx
    have hWx := A.mul_mem h.WA hx
    have e1 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) (W * x) = Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) x := by
      rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_mul]
      exact gaussNorm_mul_of_convergesOnClosedBall (hconv' W h.WA) (hconv' x hx) (by rw [← map_mul]; exact hconv' _ hWx) hρ'
    rw [e1, gaussNorm_mul_of_mem h h.WA hx]
    calc Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) W * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ (lm * ρ) x ≤ (max t lm * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W) * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ x :=
          mul_le_mul' hW' (gaussNorm_le_of_forall_gaussNormTerm_le fun m => (gaussNormTerm_le_of_radius_le (mul_le_of_le_one_left zero_le hlm1.le) m).trans
            (gaussNormTerm_le_gaussNorm (h.conv x hx) m))
      _ = max t lm * (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ x) := by ring

theorem gaussNorm_le_mul_of_residueSeminorm_eq_zero (h : DivisionHypotheses v θ ρ A W) {ρ' ϑ : ℝ≥0} (hρ' : ρ' ≤ ρ) (hϑ1 : ϑ < 1)
    (hWx : ∀ x ∈ A, Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (W * x) ≤ ϑ * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (W * x)) {g : K} (hg : g ∈ A)
    (hQ : residueSeminorm v θ ρ A W g = 0) : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g ≤ ϑ * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ g := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g := lt_of_le_of_lt zero_le hlt
  have hε : residueSeminorm v θ ρ A W g < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g / 2 := by rw [hQ]; exact half_pos hpos
  obtain ⟨⟨x, hx⟩, hx'⟩ := exists_lt_of_ciInf_lt hε
  simp only at hx'
  have hWxA := A.mul_mem h.WA hx
  have hconv' : ∀ g ∈ A, ConvergesOnClosedBall v ρ' (θ g) := fun g hg => (h.conv g hg).mono hρ'
  have hsplit : g = (g - W * x) + W * x := by ring
  have h1 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g ≤ max (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (g - W * x)) (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (W * x)) := by
    conv_lhs => rw [hsplit]
    rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, map_add]
    exact gaussNorm_add_le_max (hconv' _ (A.sub_mem hg hWxA)) (hconv' _ hWxA)
  have h2 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (g - W * x) ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x) :=
    gaussNorm_le_of_forall_gaussNormTerm_le fun m => (gaussNormTerm_le_of_radius_le hρ' m).trans (gaussNormTerm_le_gaussNorm (h.conv _ (A.sub_mem hg hWxA)) m)
  have h3 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) ≤ max (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ g) (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)) := by
    have := gaussNorm_add_le_max_of_mem h hg (A.neg_mem (A.sub_mem hg hWxA))
    rwa [show g + -(g - W * x) = W * x by ring, gaussNorm_neg] at this
  have hhalf : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g / 2 < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g := half_lt_self hpos
  have hA : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (g - W * x) < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g := lt_of_le_of_lt (h2.trans hx'.le) hhalf
  have hB : ϑ * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g := by
    refine lt_of_le_of_lt (mul_le_mul' le_rfl h3) ?_
    rcases le_total (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ g) (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x)) with hc | hc
    · rw [max_eq_right hc]
      exact lt_of_le_of_lt ((mul_le_of_le_one_left zero_le hϑ1.le).trans hx'.le) hhalf
    · rw [max_eq_left hc]; exact hlt
  exact absurd (h1.trans_lt (max_lt hA (lt_of_le_of_lt (hWx x hx) hB))) (lt_irrefl _)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
