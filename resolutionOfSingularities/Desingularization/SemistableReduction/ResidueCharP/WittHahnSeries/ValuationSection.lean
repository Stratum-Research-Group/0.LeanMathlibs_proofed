import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.DivisibleKernelSection

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem MixedCharValuedField.valuation_units_ne_zero {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) (x : D.Fˣ) : ((D.v (x : D.F) : ℝ≥0) : ℝ) ≠ 0 :=
  NNReal.coe_ne_zero.2 ((D.v.ne_zero_iff).2 x.ne_zero)

noncomputable def MixedCharValuedField.negLogValuationHom {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) : Additive D.Fˣ →+ ℝ where
  toFun x := -Real.log ((D.v ((Additive.toMul x : D.Fˣ) : D.F) : ℝ≥0) : ℝ)
  map_zero' := by simp
  map_add' x y := by
    rw [toMul_add, Units.val_mul, map_mul, NNReal.coe_mul, Real.log_mul (D.valuation_units_ne_zero _) (D.valuation_units_ne_zero _)]
    ring

theorem MixedCharValuedField.valuation_eq_exp_neg_negLogValuationHom {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) (x : Additive D.Fˣ) :
    ((D.v ((Additive.toMul x : D.Fˣ) : D.F) : ℝ≥0) : ℝ) = Real.exp (-D.negLogValuationHom x) := by
  change _ = Real.exp (- -Real.log _)
  rw [neg_neg, Real.exp_log (lt_of_le_of_ne (NNReal.coe_nonneg _) (D.valuation_units_ne_zero _).symm)]

theorem exists_valueSection_mem_subgroup {p : ℕ} {e : ℝ} (he : 0 < e) {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) (H : Subgroup D.Fˣ)
    (hsurj : ∀ x : D.Fˣ, ∃ y ∈ H, D.v (y : D.F) = D.v (x : D.F))
    (hdiv : ∀ u ∈ H, D.v (u : D.F) = 1 → ∀ n : ℕ, 0 < n → ∃ w ∈ H, D.v (w : D.F) = 1 ∧ w ^ n = u)
    (hp : ∃ y ∈ H, (y : D.F) = (p : D.F)) :
    ∃ s : D.ValueSection, ∀ g, D.IsValue g → ∃ y ∈ H, (y : D.F) = s.s g := by
  obtain ⟨pu, hpu, hpe⟩ := hp
  let φ : Additive H →+ ℝ := D.negLogValuationHom.comp (MonoidHom.toAdditive H.subtype)
  have hφ : ∀ k : Additive H, ((D.v (((Additive.toMul k : H) : D.Fˣ) : D.F) : ℝ≥0) : ℝ) = Real.exp (-φ k) :=
    fun k => D.valuation_eq_exp_neg_negLogValuationHom (MonoidHom.toAdditive H.subtype k)
  have hφ' : ∀ (k : Additive H) (g : ℝ), ((D.v (((Additive.toMul k : H) : D.Fˣ) : D.F) : ℝ≥0) : ℝ) = Real.exp (-g) → φ k = g :=
    fun k g h => by
      have h1 := Real.exp_injective ((hφ k).symm.trans h)
      linarith
  have hval : ∀ g, D.IsValue g → ∃ k : Additive H, φ k = g := by
    rintro g ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, NNReal.coe_zero] at hx
      exact (Real.exp_pos _).ne hx
    obtain ⟨y, hy, hyx⟩ := hsurj (Units.mk0 x hx0)
    refine ⟨Additive.ofMul ⟨y, hy⟩, hφ' _ g ?_⟩
    change ((D.v (y : D.F) : ℝ≥0) : ℝ) = _
    rw [hyx]
    exact hx
  have hdiv' : ∀ u, φ u = 0 → ∀ n : ℕ, 0 < n → ∃ w, φ w = 0 ∧ n • w = u := by
    intro u hu n hn
    have h1 := hφ u
    rw [hu, neg_zero, Real.exp_zero, NNReal.coe_eq_one] at h1
    obtain ⟨w, hw, hw1, hwn⟩ := hdiv _ (Additive.toMul u : H).2 h1 n hn
    refine ⟨Additive.ofMul ⟨w, hw⟩, hφ' _ 0 ?_, ?_⟩
    · change ((D.v (w : D.F) : ℝ≥0) : ℝ) = _
      rw [hw1, neg_zero, Real.exp_zero, NNReal.coe_one]
    · rw [← ofMul_pow]
      exact congrArg Additive.ofMul (Subtype.ext hwn)
  have hp0 : φ (Additive.ofMul ⟨pu, hpu⟩) = e := hφ' _ e (by
    change ((D.v (pu : D.F) : ℝ≥0) : ℝ) = _
    rw [hpe]
    exact D.v_p)
  obtain ⟨s, h1, h2, h3⟩ := exists_addSection_of_divisible_ker φ hdiv' (Additive.ofMul ⟨pu, hpu⟩) (by rw [hp0]; exact he.ne')
  refine ⟨⟨fun g => (((Additive.toMul (s g) : H) : D.Fˣ) : D.F), ?_, ?_, ?_⟩, fun g _ => ⟨_, (Additive.toMul (s g) : H).2, rfl⟩⟩
  · intro g hg
    obtain ⟨k, rfl⟩ := hval g hg
    rw [hφ, h1]
  · intro g h hg hh
    obtain ⟨k, rfl⟩ := hval g hg
    obtain ⟨k', rfl⟩ := hval h hh
    rw [h2]
    rfl
  · rw [hp0] at h3
    change (((Additive.toMul (s e) : H) : D.Fˣ) : D.F) = _
    rw [h3]
    exact hpe

theorem MixedCharValuedField.natCast_p_ne_zero {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : MixedCharValuedField p e kF) : (p : D.F) ≠ 0 := by
  intro h
  have h1 := D.v_p
  rw [h, map_zero, NNReal.coe_zero] at h1
  exact (Real.exp_pos _).ne h1

theorem existsValuationSection : ExistsValuationSection.{u} := by
  intro p _ e he kF _ D _
  obtain ⟨s, -⟩ := exists_valueSection_mem_subgroup he D ⊤ (fun x => ⟨x, trivial, rfl⟩) (by
    intro u _ hu n hn
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : D.F) hn
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hw
      exact u.ne_zero hw.symm
    refine ⟨Units.mk0 w hw0, trivial, ?_, Units.ext hw⟩
    have h1 : D.v w ^ n = 1 := by rw [← map_pow, hw, hu]
    exact (pow_eq_one_iff.1 h1).resolve_right hn.ne') ⟨Units.mk0 (p : D.F) D.natCast_p_ne_zero, trivial, rfl⟩
  exact ⟨s⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
