import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ValuationSection
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.IntCastMatching

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem exists_lt_one_of_prod_lt_one (m : Multiset ℝ≥0) : m.prod < 1 → ∃ a ∈ m, a < 1 := by
  induction m using Multiset.induction_on with
  | empty => intro h; simp at h
  | cons a m ih =>
    intro h
    rw [Multiset.prod_cons] at h
    by_cases ha : a < 1
    · exact ⟨a, Multiset.mem_cons_self a m, ha⟩
    · by_cases hm : m.prod < 1
      · obtain ⟨b, hb, hb1⟩ := ih hm
        exact ⟨b, Multiset.mem_cons_of_mem hb, hb1⟩
      · exact absurd h (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 ha) (not_lt.1 hm)))

theorem exists_pow_eq_of_valuation_one_sub_lt_one {F : Type u} [Field F] [IsAlgClosed F] (v : Valuation F ℝ≥0) (x : F) (hx : v (1 - x) < 1) (n : ℕ)
    (hn : 0 < n) : ∃ w : F, w ^ n = x ∧ v (1 - w) < 1 := by
  have hm : (Polynomial.X ^ n - Polynomial.C x : Polynomial F).Monic := Polynomial.monic_X_pow_sub_C x hn.ne'
  have h1 := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C x : Polynomial F)).eval_eq_prod_roots_of_monic hm 1
  have h2 : (Polynomial.X ^ n - Polynomial.C x : Polynomial F).eval 1 = 1 - x := by simp
  rw [h2] at h1
  rw [h1, map_multiset_prod, Multiset.map_map] at hx
  obtain ⟨a, ha, ha1⟩ := exists_lt_one_of_prod_lt_one _ hx
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
  refine ⟨w, ?_, ha1⟩
  have h3 := (Polynomial.mem_roots hm.ne_zero).1 hw
  rw [Polynomial.IsRoot.def] at h3
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h3
  exact sub_eq_zero.1 h3

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {kF κ : Type u} [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
  {D : MixedCharValuedField p e kF} {ι : kF →+* κ} {j : D.F →+* TeichmullerSeries p e κ}

theorem leadingCoeff_ne_zero (h01 : ZeroAndOneEqSingle.{u}) (he : 0 < e) {y : TeichmullerSeries p e κ} (hy : y ≠ 0) : y.leadingCoeff ≠ 0 := by
  have h0 : (0 : TeichmullerSeries p e κ) = zeroSeries := (h01 p e he κ).1
  intro h
  have h1 : y.toH = 0 := HahnSeries.coeff_order_eq_zero.1 h
  refine hy ?_
  rw [h0]
  refine TeichmullerSeries.ext fun g => ?_
  change y.toH.coeff g = (0 : HahnSeries ℝ κ).coeff g
  rw [h1]

theorem valuation_eq_exp_neg_order_of_norm (hnorm : ∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) {x : D.F} (hx : x ≠ 0) :
    ((D.v x : ℝ≥0) : ℝ) = Real.exp (-(j x).order) := by
  rw [← hnorm, NormedFieldModel.norm_def, if_neg ((map_ne_zero j).2 hx)]

theorem leadingCoeff_map_of_valuation_eq_one (hnorm : ∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) (hres : ∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u))
    {x : D.F} (hx : D.v x = 1) : (j x).leadingCoeff = ι (D.ρ ⟨x, hx.le⟩) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  have h1 := valuation_eq_exp_neg_order_of_norm hnorm hx0
  rw [hx, NNReal.coe_one] at h1
  have h2 := (Real.exp_eq_one_iff _).1 h1.symm
  have hord : (j x).order = 0 := by linarith
  change (j x).coeff (j x).order = _
  rw [hord]
  exact hres ⟨x, hx.le⟩

theorem leadingCoeff_map_mul (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) {x y : D.F} (hx : x ≠ 0) (hy : y ≠ 0) : (j (x * y)).leadingCoeff = (j x).leadingCoeff * (j y).leadingCoeff := by
  rw [map_mul]
  exact (h3 p e he κ (j x) (j y) ((map_ne_zero j).2 hx) ((map_ne_zero j).2 hy)).2.2.1

theorem leadingCoeff_map_one (hnorm : ∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) (hres : ∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)) :
    (j 1).leadingCoeff = 1 := by
  rw [leadingCoeff_map_of_valuation_eq_one hnorm hres (map_one D.v)]
  have : (⟨1, (map_one D.v).le⟩ : D.v.integer) = 1 := rfl
  rw [this, map_one, map_one]

def leadingCoeffOneSubgroup (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) (hnorm : ∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ))
    (hres : ∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)) : Subgroup D.Fˣ where
  carrier := {x | (j (x : D.F)).leadingCoeff = 1}
  mul_mem' {a b} ha hb := by
    change (j ((a * b : D.Fˣ) : D.F)).leadingCoeff = 1
    rw [Units.val_mul, leadingCoeff_map_mul h3 he a.ne_zero b.ne_zero, show (j (a : D.F)).leadingCoeff = 1 from ha, show (j (b : D.F)).leadingCoeff = 1 from hb, mul_one]
  one_mem' := by
    change (j ((1 : D.Fˣ) : D.F)).leadingCoeff = 1
    rw [Units.val_one]
    exact leadingCoeff_map_one hnorm hres
  inv_mem' {a} ha := by
    change (j ((a⁻¹ : D.Fˣ) : D.F)).leadingCoeff = 1
    have h1 := leadingCoeff_map_mul (j := j) h3 he a.ne_zero a⁻¹.ne_zero
    rw [Units.mul_inv, leadingCoeff_map_one hnorm hres, show (j (a : D.F)).leadingCoeff = 1 from ha, one_mul] at h1
    exact h1.symm

end

theorem existsSectionOfIsometricEmbedding_of_singleMulSingle (h01 : ZeroAndOneEqSingle.{u}) (hsm : SingleMulSingle.{u}) (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) : ExistsSectionOfIsometricEmbedding.{u} := by
  intro p _ e he kF κ _ _ _ _ _ D _ ι j hnorm hres hlc
  have hmem : ∀ x : D.Fˣ, x ∈ leadingCoeffOneSubgroup h3 he hnorm hres ↔ (j (x : D.F)).leadingCoeff = 1 := fun x => Iff.rfl
  obtain ⟨s, hs⟩ := exists_valueSection_mem_subgroup he D (leadingCoeffOneSubgroup h3 he hnorm hres) (by
    intro x
    obtain ⟨a, ha⟩ := hlc (x : D.F)
    have hne : (j (x : D.F)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero h01 he ((map_ne_zero j).2 x.ne_zero)
    obtain ⟨u, rfl⟩ := D.ρ_surj a
    have hu1 : D.v (u : D.F) = 1 := le_antisymm u.2 (not_lt.1 fun h => hne (by rw [← ha, (D.ρ_ker u).2 h, map_zero]))
    have hu0 : (u : D.F) ≠ 0 := by
      intro h
      rw [h, map_zero] at hu1
      exact zero_ne_one hu1
    refine ⟨x * (Units.mk0 (u : D.F) hu0)⁻¹, (hmem _).2 ?_, ?_⟩
    · have h1 := leadingCoeff_map_mul (j := j) h3 he (x * (Units.mk0 (u : D.F) hu0)⁻¹).ne_zero hu0
      have h2 : ((x * (Units.mk0 (u : D.F) hu0)⁻¹ : D.Fˣ) : D.F) * (u : D.F) = x := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_right₀ hu0]
      rw [h2, leadingCoeff_map_of_valuation_eq_one hnorm hres hu1, ← ha] at h1
      exact (mul_right_cancel₀ (by rw [ha]; exact hne) (h1.symm.trans (one_mul _).symm))
    · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀, hu1, inv_one, mul_one]) (by
    intro u hu hu1 n hn
    have h1 : ι (D.ρ ⟨(u : D.F), hu1.le⟩) = 1 := by
      rw [← leadingCoeff_map_of_valuation_eq_one hnorm hres hu1]
      exact hu
    have h2 : D.ρ ⟨(u : D.F), hu1.le⟩ = 1 := ι.injective (by rw [h1, map_one])
    have h4 : D.v (1 - (u : D.F)) < 1 := by
      have h5 : D.ρ (1 - ⟨(u : D.F), hu1.le⟩) = 0 := by rw [map_sub, map_one, h2, sub_self]
      exact (D.ρ_ker _).1 h5
    obtain ⟨w, hw, hw1⟩ := exists_pow_eq_of_valuation_one_sub_lt_one D.v (u : D.F) h4 n hn
    have hvw : D.v w = 1 := by
      have := D.v.map_one_sub_of_lt hw1
      rwa [sub_sub_cancel] at this
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [map_zero] at hvw
      exact zero_ne_one hvw
    refine ⟨Units.mk0 w hw0, (hmem _).2 ?_, hvw, Units.ext hw⟩
    rw [Units.val_mk0, leadingCoeff_map_of_valuation_eq_one hnorm hres hvw]
    have h6 : D.ρ (1 - ⟨w, hvw.le⟩) = 0 := (D.ρ_ker _).2 hw1
    rw [map_sub, map_one, sub_eq_zero] at h6
    rw [← h6, map_one]) ⟨Units.mk0 (p : D.F) D.natCast_p_ne_zero, (hmem _).2 (by
      rw [Units.val_mk0, map_natCast]
      exact (order_natCast_p_eq_and_leadingCoeff_eq_one h01 hsm he).2.2), rfl⟩
  refine ⟨s, fun x => ?_⟩
  by_cases hx : x = 0
  · exact Or.inl ⟨hx, by rw [hx, map_zero]⟩
  have hv := valuation_eq_exp_neg_order_of_norm hnorm hx
  obtain ⟨y, hy, hys⟩ := hs _ ⟨x, hv⟩
  have hvy : ((D.v (y : D.F) : ℝ≥0) : ℝ) = Real.exp (-(j x).order) := by
    rw [hys]
    exact s.s_val _ ⟨x, hv⟩
  have hvu : D.v (x * (y : D.F)⁻¹) = 1 := by
    have h1 : D.v x = D.v (y : D.F) := NNReal.coe_injective (hv.trans hvy.symm)
    rw [map_mul, map_inv₀, h1, mul_inv_cancel₀ ((D.v.ne_zero_iff).2 y.ne_zero)]
  refine Or.inr ⟨(map_ne_zero j).2 hx, hv, ⟨x * (y : D.F)⁻¹, hvu.le⟩, ?_, ?_⟩
  · rw [← hys]
    exact inv_mul_cancel_right₀ y.ne_zero x
  · rw [← leadingCoeff_map_of_valuation_eq_one hnorm hres hvu]
    have h1 := leadingCoeff_map_mul (j := j) h3 he (mul_ne_zero hx (inv_ne_zero y.ne_zero)) y.ne_zero
    rw [inv_mul_cancel_right₀ y.ne_zero, (hmem y).1 hy, mul_one] at h1
    exact h1.symm

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
