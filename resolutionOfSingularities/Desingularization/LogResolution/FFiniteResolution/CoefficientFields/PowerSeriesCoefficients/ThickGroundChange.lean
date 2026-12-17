import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CorankZeroUniformization
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
open scoped NNReal IntermediateField
open IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ThickOfCorankZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → ThickLocalUniformization.IsThick p (Desingularization.restrict w L)

def ValueGroupFreeOfRatRank : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ (r : ℕ) (x' : Fin r → Ω), 0 < r ∧ Desingularization.MultiplicativelyIndependentValues w x' ∧ Desingularization.rationalRank (Desingularization.restrict w L) = r ∧
        (∀ i, x' i ∈ L ∧ w (x' i) ≤ 1) ∧
        ∀ b ∈ L, b ≠ 0 → ∃ e : Fin r → ℤ, w b = ∏ i, w (x' i) ^ e i

def ExistsCoefficientFieldOfCorankZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → ThickLocalUniformization.IsThick p (Desingularization.restrict w L) →
    ∀ (r : ℕ) (x' : Fin r → Ω), 0 < r → Desingularization.MultiplicativelyIndependentValues w x' → Desingularization.rationalRank (Desingularization.restrict w L) = r →
      (∀ i, x' i ∈ L ∧ w (x' i) ≤ 1) → (∀ b ∈ L, b ≠ 0 → ∃ e : Fin r → ℤ, w b = ∏ i, w (x' i) ^ e i) →
      ∃ κ' : Subfield Ω, IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧
        (∀ a ∈ κ', w a ≤ 1) ∧ ThickLocalUniformization.InValuationClosure w (κ' : Set Ω) (L : Set Ω) ∧
        (∀ b ∈ L, w b = 1 → ∃ c ∈ κ', w (b - c) < 1) ∧
        (∃ (ι : κ →+* Ω) (ρ : ℝ≥0), ρ < 1 ∧ ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ ρ) ∧
        (∃ (N : ℕ) (τ₁ : Fin N → L) (τ₂ : Fin N → IntermediateField.adjoin κ' (Set.range x')),
          (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) ∧ ThickLocalUniformization.IsPBasis p τ₁ ∧ ThickLocalUniformization.IsPBasis p τ₂) ∧
        GroundFieldChange.GroundChangeDirection w κ' κ L

def ImmediateSeparableSubsetClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ' : Subfield Ω), IsTriviallyValued w κ' → ∀ (r : ℕ) (x' : Fin r → Ω), Desingularization.MultiplicativelyIndependentValues w x' →
    ∀ (M : ℕ) (y : Fin M → Ω), (∀ j, IsSeparable (IntermediateField.adjoin κ' (Set.range x')) (y j)) →
      (∀ a ∈ IntermediateField.adjoin κ' (Set.range x' ∪ Set.range y), a ≠ 0 →
        ∃ c ∈ IntermediateField.adjoin κ' (Set.range x'), w (a - c) < w a) →
      ThickLocalUniformization.InValuationClosure w (IntermediateField.adjoin κ' (Set.range x' ∪ Set.range y) : Set Ω)
        (IntermediateField.adjoin κ' (Set.range x') : Set Ω)

namespace ValuationClosure
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem inValuationClosure_of_subset {A B : Set Ω} (h : A ⊆ B) : ThickLocalUniformization.InValuationClosure w A B := by
  intro a ha ε hε
  exact ⟨a, h ha, by simpa using hε⟩

theorem inValuationClosure_trans {A B C : Set Ω} (h1 : ThickLocalUniformization.InValuationClosure w A B) (h2 : ThickLocalUniformization.InValuationClosure w B C) :
    ThickLocalUniformization.InValuationClosure w A C := by
  intro a ha ε hε
  obtain ⟨b, hb, hab⟩ := h1 a ha ε hε
  obtain ⟨c, hc, hbc⟩ := h2 b hb ε hε
  refine ⟨c, hc, ?_⟩
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hab hbc)

theorem exists_sub_lt_of_inValuationClosure {A B C : Set Ω} (hAB : ThickLocalUniformization.InValuationClosure w A B)
    (hB : ∀ b ∈ B, b ≠ 0 → ∃ c ∈ C, w (b - c) < w b) : ∀ a ∈ A, a ≠ 0 → ∃ c ∈ C, w (a - c) < w a := by
  intro a ha ha0
  have hwa : 0 < w a := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).mpr ha0
  obtain ⟨b, hb, hab⟩ := hAB a ha (w a) hwa
  have hwb : w b = w a := by
    have h := Valuation.map_eq_of_sub_lt w (show w (b - a) < w a by rwa [Valuation.map_sub_swap])
    exact h
  have hb0 : b ≠ 0 := by
    intro h; rw [h, map_zero] at hwb; exact (ne_of_gt hwa) hwb.symm
  obtain ⟨c, hc, hbc⟩ := hB b hb hb0
  refine ⟨c, hc, ?_⟩
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hab (hwb ▸ hbc))

end ValuationClosure

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ValuationClosure
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem groundChangeDirection_of_lift {κ κ' : Subfield Ω} (hball : ∀ a ∈ κ', w a ≤ 1)
    (K : IntermediateField κ' Ω) (ι : κ →+* Ω) (ρ : ℝ≥0) (hρ : ρ < 1)
    (hι : ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ ρ) : GroundFieldChange.GroundChangeDirection w κ κ' K := by
  classical
  let ι' : κ →+* κ'.toSubring := ι.codRestrict κ'.toSubring (fun a => (hι a).1)
  refine ⟨⊥, κ'.toSubring, ⊥, (Ideal.Quotient.mk ⊥).comp ι', ρ, Subalgebra.fg_bot, ?_, ?_, hρ, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    exact ⟨K.algebraMap_mem c, hball _ c.2⟩
  · ext f
    simp only [Subfield.coe_toSubring, SetLike.mem_coe, Desingularization.LogResolution.LocalMonomialization.centerLocalization, Set.mem_ofPred_eq]
    constructor
    · intro hf
      refine ⟨f, Algebra.mem_bot.mpr ⟨⟨f, hf⟩, rfl⟩, 1, one_mem _, map_one w, (div_one f).symm⟩
    · rintro ⟨g, hg, h, hh, _, rfl⟩
      obtain ⟨g', rfl⟩ := Algebra.mem_bot.mp hg
      obtain ⟨h', rfl⟩ := Algebra.mem_bot.mp hh
      exact div_mem g'.2 h'.2
  · intro x hx
    rw [Ideal.mem_bot] at hx
    rw [hx]; simp
  · intro a y hy
    have h1 : y = ι' a := by
      have := Ideal.Quotient.eq.mp hy
      rw [Ideal.mem_bot, sub_eq_zero] at this
      exact this
    rw [h1]
    exact (hι a).2

end ValuationClosure
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ValuationClosure
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_adjoin_sub_lt_of_generates_values_residues {κ : Subfield Ω} {L : IntermediateField κ Ω} {κ' : Subfield Ω} {r : ℕ} {x' : Fin r → Ω}
    (hx : ∀ i, x' i ∈ L) (hx0 : ∀ i, x' i ≠ 0)
    (hval : ∀ b ∈ L, b ≠ 0 → ∃ e : Fin r → ℤ, w b = ∏ i, w (x' i) ^ e i)
    (hres : ∀ b ∈ L, w b = 1 → ∃ c ∈ κ', w (b - c) < 1) :
    ∀ b ∈ L, b ≠ 0 → ∃ c ∈ IntermediateField.adjoin κ' (Set.range x'), w (b - c) < w b := by
  intro b hb hb0
  obtain ⟨e, he⟩ := hval b hb hb0
  set m : Ω := ∏ i, x' i ^ e i with hm
  have hmL : m ∈ L := prod_mem fun i _ => zpow_mem (hx i) _
  have hmK : m ∈ IntermediateField.adjoin κ' (Set.range x') :=
    prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin κ' (Set.range x') (Set.mem_range_self i)) _
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx0 i)
  have hwm : w m = w b := by rw [he, hm, map_prod]; simp [map_zpow₀]
  have hwm0 : w m ≠ 0 := (Valuation.ne_zero_iff w).mpr hm0
  have hq : w (b / m) = 1 := by rw [map_div₀, hwm, div_self (hwm ▸ hwm0)]
  obtain ⟨c₀, hc₀, hc⟩ := hres (b / m) (div_mem hb hmL) hq
  have hc₀K : c₀ ∈ IntermediateField.adjoin κ' (Set.range x') :=
    (IntermediateField.adjoin κ' (Set.range x')).algebraMap_mem (show ↥κ' from ⟨c₀, hc₀⟩)
  refine ⟨c₀ * m, mul_mem hc₀K hmK, ?_⟩
  have : b - c₀ * m = (b / m - c₀) * m := by field_simp
  rw [this, map_mul, ← hwm]
  calc w (b / m - c₀) * w m < 1 * w m := mul_lt_mul_of_pos_right hc (pos_iff_ne_zero.mpr hwm0)
    _ = w m := one_mul _

theorem isRankOneFunctionFieldValuation_adjoin {κ' : Subfield Ω} (hκ' : IsTriviallyValued w κ') {r : ℕ} (hr : 0 < r) {x' : Fin r → Ω}
    (hx : Desingularization.MultiplicativelyIndependentValues w x') : Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict w (IntermediateField.adjoin κ' (Set.range x'))) := by
  classical
  refine ⟨?_, fun c hc => ?_, ⟨x' ⟨0, hr⟩, IntermediateField.subset_adjoin κ' _ ⟨_, rfl⟩⟩, ?_, ?_⟩
  · rw [IntermediateField.essFiniteType_iff]
    exact ⟨Finset.univ.image x', by simp⟩
  · have hc' : (c : Ω) ≠ 0 := by exact_mod_cast hc
    have h := hκ' c hc'
    simp only [Desingularization.restrict, Valuation.comap_apply] at h ⊢
    exact h
  · simpa [Desingularization.restrict] using (Valuation.ne_zero_iff w).mpr (hx.1 ⟨0, hr⟩)
  · intro h1
    have h1' : w (x' ⟨0, hr⟩) = 1 := by simpa [Desingularization.restrict] using h1
    have h := hx.2 (Pi.single ⟨0, hr⟩ 1) (by
      rw [Fintype.prod_eq_single ⟨0, hr⟩ (fun j hj => by simp [hj])]
      simp [h1'])
    have := congrFun h ⟨0, hr⟩
    simp at this

section
variable (p : ℕ) [Fact p.Prime]

theorem isThick_of_inValuationClosure_of_pBasis {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₁ κ₂ : Subfield Ω)
    (L₁ : IntermediateField κ₁ Ω) (L₂ : IntermediateField κ₂ Ω)
    (h21 : ThickLocalUniformization.InValuationClosure w (L₂ : Set Ω) (L₁ : Set Ω))
    (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w L₁)) (N : ℕ) (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂) (hτ : ∀ i, (τ₁ i : Ω) = τ₂ i)
    (hτ1 : ∀ i, w (τ₁ i : Ω) ≤ 1) (h1 : ThickLocalUniformization.IsPBasis p τ₁) (h2 : ThickLocalUniformization.IsPBasis p τ₂) :
    ThickLocalUniformization.IsThick p (Desingularization.restrict w L₂) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨c₁, hc₁, hb⟩ := GroundFieldChange.exists_pos_mul_pow_le_valuation_sum_of_isThick p hth (fun I : Fin N → Fin p => ∏ i, τ₁ i ^ (I i : ℕ)) (by
    intro a ha
    obtain ⟨a0, -, huniq⟩ := h1 0
    have e1 := huniq a ha.symm
    have e2 := huniq 0 (by simp [zero_pow hp0])
    intro I
    rw [e1, ← e2]
    rfl)
  set δ : ℝ≥0 := min 1 c₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : min 1 c₁ ≤ 1 := min_le_left _ _
    rw [hδ]; calc min 1 c₁ / 2 ≤ 1 / 2 := by gcongr
      _ < 1 := by norm_num
  have hδc : δ < c₁ := by
    have : min 1 c₁ ≤ c₁ := min_le_right _ _
    rw [hδ]; calc min 1 c₁ / 2 < min 1 c₁ := by apply NNReal.half_lt_self; exact (lt_min one_pos hc₁).ne'
      _ ≤ c₁ := this
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isThick_of_components p (Desingularization.restrict w L₂) τ₂ h2 c₁ hc₁ ?_
  intro a I
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_sum,
    IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_prod]
  by_cases ha : ((a I : L₂) : Ω) = 0
  · rw [ha, map_zero, zero_pow hp0, mul_zero]; exact zero_le
  set s := w ((a I : L₂) : Ω) with hs
  have hs0 : 0 < s := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr ha)
  set ε := s * δ with hεdef
  have hε : 0 < ε := mul_pos hs0 hδ0
  have hεs : ε < s := by
    calc ε = s * δ := rfl
      _ < s * 1 := mul_lt_mul_of_pos_left hδ1 hs0
      _ = s := mul_one s
  have happ := fun J => h21 ((a J : L₂) : Ω) (a J).2 ε hε
  choose a' ha'L ha'ε using happ
  let A : (Fin N → Fin p) → L₁ := fun J => ⟨a' J, ha'L J⟩
  have key := hb A I
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_sum,
    IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_prod] at key
  have hA : ∀ J, ((A J : L₁) : Ω) = a' J := fun J => rfl
  simp only [hA, hτ] at key
  have hwI : w (a' I) = s := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le (ha'ε I) hεs.le
  rw [hwI] at key
  set S := ∑ J, (∏ i, ((τ₂ i : L₂) : Ω) ^ (J i : ℕ)) * ((a J : L₂) : Ω) ^ p with hS
  set S' := ∑ J, (∏ i, ((τ₂ i : L₂) : Ω) ^ (J i : ℕ)) * a' J ^ p with hS'
  have hdiff : w (S' - S) ≤ ε ^ p := by
    have : S' - S = ∑ J, (∏ i, ((τ₂ i : L₂) : Ω) ^ (J i : ℕ)) * (a' J - (a J : Ω)) ^ p := by
      rw [hS, hS', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [sub_pow_char]; ring
    rw [this]
    refine Valuation.map_sum_le w fun J _ => ?_
    rw [map_mul, map_pow]
    have hpr : w (∏ i, ((τ₂ i : L₂) : Ω) ^ (J i : ℕ)) ≤ 1 := by
      rw [map_prod]
      refine Finset.prod_le_one' fun i _ => ?_
      rw [map_pow, ← hτ i]
      exact pow_le_one' (hτ1 i) _
    calc w (∏ i, ((τ₂ i : L₂) : Ω) ^ (J i : ℕ)) * w (a' J - (a J : Ω)) ^ p ≤ 1 * ε ^ p := by
          gcongr
          rw [Valuation.map_sub_swap]; exact (ha'ε J).le
      _ = ε ^ p := one_mul _
  have hεp : ε ^ p < c₁ * s ^ p := by
    have hpos : 0 < p := Nat.pos_of_ne_zero hp0
    calc ε ^ p = s ^ p * δ ^ p := by rw [hεdef, mul_pow]
      _ ≤ s ^ p * δ := by gcongr; exact pow_le_of_le_one hδ0.le hδ1.le hp0
      _ < s ^ p * c₁ := mul_lt_mul_of_pos_left hδc (pow_pos hs0 _)
      _ = c₁ * s ^ p := mul_comm _ _
  have hS'le : w S' ≤ max (w S) (w (S' - S)) := by
    have : S' = S + (S' - S) := by ring
    conv_lhs => rw [this]
    exact w.map_add _ _
  rcases le_max_iff.mp (key.trans hS'le) with h | h
  · exact h
  · exact absurd (h.trans hdiff) (not_le.mpr hεp)

end

end ValuationClosure

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
