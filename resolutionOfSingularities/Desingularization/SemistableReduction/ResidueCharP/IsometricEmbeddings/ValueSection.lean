import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.DivisibleKernelSection
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem ValuedFieldWithResidue.coe_valuation_unit_ne_zero {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) (x : D.Fˣ) : ((D.v (x : D.F) : ℝ≥0) : ℝ) ≠ 0 :=
  NNReal.coe_ne_zero.2 ((D.v.ne_zero_iff).2 x.ne_zero)

noncomputable def ValuedFieldWithResidue.negLogValuation {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) : Additive D.Fˣ →+ ℝ where
  toFun x := -Real.log ((D.v ((Additive.toMul x : D.Fˣ) : D.F) : ℝ≥0) : ℝ)
  map_zero' := by simp
  map_add' x y := by
    rw [toMul_add, Units.val_mul, map_mul, NNReal.coe_mul, Real.log_mul (D.coe_valuation_unit_ne_zero _) (D.coe_valuation_unit_ne_zero _)]
    ring

theorem ValuedFieldWithResidue.coe_valuation_eq_exp_neg_negLogValuation {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) (x : Additive D.Fˣ) :
    ((D.v ((Additive.toMul x : D.Fˣ) : D.F) : ℝ≥0) : ℝ) = Real.exp (-D.negLogValuation x) := by
  change _ = Real.exp (- -Real.log _)
  rw [neg_neg, Real.exp_log (lt_of_le_of_ne (NNReal.coe_nonneg _) (D.coe_valuation_unit_ne_zero _).symm)]

theorem exists_valueSection_of_subgroup {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) (H : Subgroup D.Fˣ)
    (hsurj : ∀ x : D.Fˣ, ∃ y ∈ H, D.v (y : D.F) = D.v (x : D.F))
    (hdiv : ∀ u ∈ H, D.v (u : D.F) = 1 → ∀ n : ℕ, 0 < n → ∃ w ∈ H, D.v (w : D.F) = 1 ∧ w ^ n = u)
    : ∃ s : D.ValueSection, ∀ g, D.IsValue g → ∃ y ∈ H, (y : D.F) = s.s g := by
  by_cases htriv : ∀ y ∈ H, D.v (y : D.F) = 1
  · refine ⟨⟨fun _ => 1, ?_, fun _ _ _ _ => (mul_one 1).symm⟩, fun g _ => ⟨1, H.one_mem, rfl⟩⟩
    rintro g ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, NNReal.coe_zero] at hx
      exact (Real.exp_pos _).ne hx
    obtain ⟨y, hy, hyx⟩ := hsurj (Units.mk0 x hx0)
    rw [htriv y hy, Units.val_mk0] at hyx
    rw [map_one, ← hx, ← hyx]
  push Not at htriv
  obtain ⟨pu, hpu, hp1⟩ := htriv
  let φ : Additive H →+ ℝ := D.negLogValuation.comp (MonoidHom.toAdditive H.subtype)
  have hφ : ∀ k : Additive H, ((D.v (((Additive.toMul k : H) : D.Fˣ) : D.F) : ℝ≥0) : ℝ) = Real.exp (-φ k) :=
    fun k => D.coe_valuation_eq_exp_neg_negLogValuation (MonoidHom.toAdditive H.subtype k)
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
  have hp0 : φ (Additive.ofMul ⟨pu, hpu⟩) ≠ 0 := fun h => hp1 (by
    have := hφ (Additive.ofMul ⟨pu, hpu⟩)
    rw [h, neg_zero, Real.exp_zero] at this
    change ((D.v (pu : D.F) : ℝ≥0) : ℝ) = 1 at this
    exact_mod_cast this)
  obtain ⟨s, h1, h2, -⟩ := TeichmullerExpansion.TeichmullerSeries.exists_addSection_of_divisible_ker φ hdiv' (Additive.ofMul ⟨pu, hpu⟩) hp0
  refine ⟨⟨fun g => (((Additive.toMul (s g) : H) : D.Fˣ) : D.F), ?_, ?_⟩, fun g _ => ⟨_, (Additive.toMul (s g) : H).2, rfl⟩⟩
  · intro g hg
    obtain ⟨k, rfl⟩ := hval g hg
    rw [hφ, h1]
  · intro g h hg hh
    obtain ⟨k, rfl⟩ := hval g hg
    obtain ⟨k', rfl⟩ := hval h hh
    rw [h2]
    rfl

theorem existsValueSection : ExistsValueSection.{u} := by
  intro kF _ D _
  obtain ⟨s, -⟩ := exists_valueSection_of_subgroup D ⊤ (fun x => ⟨x, trivial, rfl⟩) (by
    intro u _ hu n hn
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : D.F) hn
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hw
      exact u.ne_zero hw.symm
    refine ⟨Units.mk0 w hw0, trivial, ?_, Units.ext hw⟩
    have h1 : D.v w ^ n = 1 := by rw [← map_pow, hw, hu]
    exact (pow_eq_one_iff.1 h1).resolve_right hn.ne')
  exact ⟨s⟩

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
