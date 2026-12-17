import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.LogIntegral
import Desingularization.SemistableReduction.ValuedFields.Charts.MonomialMembership
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem exp_neg_epsilon_le {C C' : MonomialChart w K} {J : Ω} (h : C.Dominates C') (hJ : C.IsLogJacobian C' J) : C.expNegEpsilon ≤ w J :=
  csInf_le (OrderBot.bddBelow _) ⟨C', J, h, hJ, rfl⟩

theorem epsilon_nonempty (hD : ValuationCharts.IsDualBasis k Ω w) (C : MonomialChart w K) :
    {a | ∃ (C' : MonomialChart w K) (J : Ω), C.Dominates C' ∧ C.IsLogJacobian C' J ∧ a = w J}.Nonempty :=
  ⟨1, C, 1, MonomialChart.Dominates.refl C, isLogJacobian_self hD C, (map_one w).symm⟩

theorem le_exp_neg_epsilon (hD : ValuationCharts.IsDualBasis k Ω w) {C : MonomialChart w K} {m : ℝ≥0}
    (h : ∀ (C' : MonomialChart w K) (J : Ω), C.Dominates C' → C.IsLogJacobian C' J → m ≤ w J) : m ≤ C.expNegEpsilon :=
  le_csInf (epsilon_nonempty hD C) (by rintro _ ⟨C', J, h1, h2, rfl⟩; exact h C' J h1 h2)

noncomputable def toValuedField (D : Derivation k K Ω) (h : ∀ f, D f ∈ K) : Derivation k K K :=
  Derivation.mk'
    { toFun := fun f => ⟨D f, h f⟩
      map_add' := fun a b => Subtype.ext (map_add D a b)
      map_smul' := fun c a => Subtype.ext (D.map_smul c a) }
    (fun a b => Subtype.ext (D.leibniz a b))

theorem epsilon_lt_top (hD : ValuationCharts.IsDualBasis k Ω w) : IsEpsilonFinite k Ω w := by
  intro K hT C
  obtain ⟨d, hd⟩ := (hD K C).1
  have hK := ((hD K C).2 d hd).2.2.1
  choose Mi hMi using fun i => hT (toValuedField (d i) (hK i))
  set M : ℝ≥0 := Finset.univ.sup Mi with hMdef
  have hM : ∀ i (f : K), w (d i f) ≤ M * w (f : Ω) := fun i f =>
    (hMi i f).trans (mul_le_mul_left (Finset.le_sup (Finset.mem_univ i)) _)
  have hB := jacobian_le_bound hD K C d M hd hM
  have h1 := hB C 1 (isLogJacobian_self hD C)
  rw [map_one, mul_one] at h1
  have hpos : 0 < M ^ (C.r + C.c + C.s) := lt_of_lt_of_le one_pos h1
  refine lt_of_lt_of_le (inv_pos.2 hpos) (le_exp_neg_epsilon hD fun C' J _ hJ => ?_)
  calc (M ^ (C.r + C.c + C.s))⁻¹ = (M ^ (C.r + C.c + C.s))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (M ^ (C.r + C.c + C.s))⁻¹ * (M ^ (C.r + C.c + C.s) * w J) := by gcongr; exact hB C' J hJ
    _ = w J := inv_mul_cancel_left₀ hpos.ne' _

theorem epsilon_add (hD : ValuationCharts.IsDualBasis k Ω w) (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w) : IsEpsilonAdditive k Ω w := by
  intro K hE C C' J hLE hJ
  have hJ0 : 0 < w J := pos_iff_ne_zero.2 (by simpa using isLogJacobian_ne_zero hD hJ)
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ hJ0]
    refine le_exp_neg_epsilon hD fun C'' J' h' hJ' => ?_
    obtain ⟨J'', hJ''⟩ := (jacobian_unique hD K C C'').1
    rw [div_le_iff₀ hJ0, mul_comm, ← jacobian_mul hD K C C' C'' J J' J'' hJ hJ' hJ'']
    exact exp_neg_epsilon_le (hLE.trans h') hJ''
  · refine le_exp_neg_epsilon hD fun C₁ J₁ h₁ hJ₁ => ?_
    obtain ⟨C₂, h12, h'2⟩ := (hO K).2 hE C₁ C'
    obtain ⟨J₁₂, hJ₁₂⟩ := (jacobian_unique hD K C₁ C₂).1
    obtain ⟨J'₂, hJ'₂⟩ := (jacobian_unique hD K C' C₂).1
    obtain ⟨J₂, hJ₂⟩ := (jacobian_unique hD K C C₂).1
    calc w J * C'.expNegEpsilon ≤ w J * w J'₂ := by gcongr; exact exp_neg_epsilon_le h'2 hJ'₂
      _ = w J₂ := (jacobian_mul hD K C C' C₂ J J'₂ J₂ hJ hJ'₂ hJ₂).symm
      _ = w J₁ * w J₁₂ := jacobian_mul hD K C C₁ C₂ J₁ J₁₂ J₂ hJ₁ hJ₁₂ hJ₂
      _ ≤ w J₁ := mul_le_of_le_one_right zero_le (valuation_jacobian_le_one hD (Le.relation_of_le h12) hJ₁₂)

theorem exp_neg_epsilon_mono (hD : ValuationCharts.IsDualBasis k Ω w) (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w) (hE : LocalUniformizationAbove w K) {C C' : MonomialChart w K} (h : C.Dominates C') :
    C.expNegEpsilon ≤ C'.expNegEpsilon := by
  obtain ⟨J, hJ⟩ := (jacobian_unique hD K C C').1
  rw [epsilon_add hD hO K hE C C' J h hJ]
  exact mul_le_of_le_one_left zero_le (valuation_jacobian_le_one hD (Le.relation_of_le h) hJ)

theorem epsilon_eq_iInf (hD : ValuationCharts.IsDualBasis k Ω w) (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w) : HasEpsilonInfimum k Ω w := by
  intro K hE hT C δ hδ
  have he : 0 < C.expNegEpsilon := epsilon_lt_top hD K hT C
  by_cases h0 : δ = 0
  · exact ⟨C, MonomialChart.Dominates.refl C, by rw [h0]; exact he⟩
  have hδ0 : 0 < δ := pos_iff_ne_zero.2 h0
  have hlt : C.expNegEpsilon < C.expNegEpsilon / δ := by
    rw [lt_div_iff₀ hδ0]
    exact mul_lt_of_lt_one_right he hδ
  obtain ⟨_, ⟨C', J, hLE, hJ, rfl⟩, hJlt⟩ := exists_lt_of_csInf_lt (epsilon_nonempty hD C) hlt
  refine ⟨C', hLE, ?_⟩
  have hJ0 : 0 < w J := pos_iff_ne_zero.2 (by simpa using isLogJacobian_ne_zero hD hJ)
  rw [lt_div_iff₀ hδ0, epsilon_add hD hO K hE C C' J hLE hJ] at hJlt
  exact lt_of_mul_lt_mul_left hJlt zero_le

theorem exists_root_lt {δ : ℝ≥0} (hδ : δ < 1) (n : ℕ) : ∃ δ' : ℝ≥0, δ' < 1 ∧ δ < δ' ^ (n + 1) := by
  obtain ⟨t, h1, h2⟩ := exists_between hδ
  refine ⟨t ^ (((n + 1 : ℕ) : ℝ)⁻¹), NNReal.rpow_lt_one h2 (by positivity), ?_⟩
  rw [NNReal.rpow_inv_natCast_pow t (Nat.succ_ne_zero n)]
  exact h1

theorem epsilon_small (hD : ValuationCharts.IsDualBasis k Ω w) (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w) (hR : LocalUniformization.IsToric k Ω w)
    (hLocalUniformizationAbove : ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → LocalUniformizationAbove w K) : IsEpsilonSmall k Ω w := by
  intro K hK hT A hA Ψ hΨ δ hδ
  have hE := hLocalUniformizationAbove K hK
  obtain ⟨C₀, hden, hsee⟩ := hE A hA Ψ hΨ
  obtain ⟨C₁, h01, h1⟩ := epsilon_eq_iInf hD hO K hE hT C₀ δ hδ
  obtain ⟨δ', hδ'1, hδ'⟩ := exists_root_lt hδ C₁.r
  obtain ⟨C₂, h12, -, -, ⟨e, -⟩, hx, hx0, -⟩ := hR K C₁ ∅ (by simp) δ' hδ'1
  refine ⟨C₂, (hden.trans_le h01).trans_le h12, fun ψ hψ =>
    ValuationCharts.Monomials.center_le_of_mem h12 (ValuationCharts.Monomials.center_le_of_mem h01 (hsee ψ hψ)), lt_of_lt_of_le h1 (exp_neg_epsilon_mono hD hO hE h12), ?_⟩
  rw [← C₂.prod_eq, map_mul, map_prod]
  have hr : C₂.r = C₁.r := by simpa using (Fintype.card_congr e).symm
  calc δ < δ' ^ (C₁.r + 1) := hδ'
    _ = δ' * ∏ _i : Fin C₂.r, δ' := by simp [hr, pow_succ']
    _ ≤ w C₂.x0 * ∏ i, w (C₂.x i) := by
        gcongr with i _
        exact hx i

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant
