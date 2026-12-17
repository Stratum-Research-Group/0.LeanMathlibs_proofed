import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Defs
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def powValuation (p : ℕ) : Prop :=
  ∀ b h : Ω, w b ≤ 1 → w h ≤ 1 → w (b ^ p - h ^ p) ≤ max (w (b - h) ^ p) (w (p : Ω))

def ImpliesSemistableReductionMixedChar (p : ℕ) : Prop :=
  ∀ (K : IntermediateField k Ω) (π : valuationRingOfClosure (k := k) w) (a : IsAdmissibleExtension w K) (b : Ω), w (p : Ω) ≤ w (algebraMap k Ω π) → b ^ p = ((a : K) : Ω) →
    (∃ h ∈ K, w (b - h) ^ p ≤ w (algebraMap k Ω π)) →
    letI := closureAlgebra w K
    ∃ h c : IsAdmissibleExtension w K, a - h ^ p = algebraMap (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) π * c

def IsInIdeal (p : ℕ) (K : IntermediateField k Ω) (b t : Ω) : Prop :=
  ∃ h c, KummerExtension.IsKummerPair w K b h c ∧ w t * w c ^ p ≤ w (p : Ω) * w b ^ (p - 1)

def ideal (p : ℕ) (K K' : IntermediateField k Ω) (b : Ω) (hb : w b ≤ 1) : Submodule (IsAdmissibleExtension w K') K' where
  carrier := {t | IsInIdeal w p K b (t : Ω)}
  zero_mem' := ⟨0, 1, ⟨K.zero_mem, K.one_mem, one_ne_zero, by simpa using hb⟩, by simp⟩
  add_mem' := by
    rintro x y ⟨h₁, c₁, P₁, e₁⟩ ⟨h₂, c₂, P₂, e₂⟩
    have key : ∀ {x y : Ω} {h₁ c₁ h₂ c₂ : Ω}, KummerExtension.IsKummerPair w K b h₂ c₂ → w x * w c₁ ^ p ≤ w (p : Ω) * w b ^ (p - 1) →
        w y * w c₂ ^ p ≤ w (p : Ω) * w b ^ (p - 1) → w c₂ ≤ w c₁ → IsInIdeal w p K b (x + y) := by
      intro x y h₁ c₁ h₂ c₂ P₂ e₁ e₂ hc
      refine ⟨h₂, c₂, P₂, ?_⟩
      have e₁' : w x * w c₂ ^ p ≤ w (p : Ω) * w b ^ (p - 1) :=
        (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hc p)).trans e₁
      rcases le_total (w x) (w y) with hxy | hxy
      · exact (mul_le_mul' ((w.map_add x y).trans (max_le hxy le_rfl)) le_rfl).trans e₂
      · exact (mul_le_mul' ((w.map_add x y).trans (max_le le_rfl hxy)) le_rfl).trans e₁'
    rcases le_total (w c₂) (w c₁) with hc | hc
    · exact key (h₁ := h₁) P₂ e₁ e₂ hc
    · have := key (x := (y : Ω)) (y := (x : Ω)) (h₁ := h₂) P₁ e₂ e₁ hc
      rwa [add_comm] at this
  smul_mem' := by
    rintro r x ⟨h, c, P, e⟩
    refine ⟨h, c, P, le_trans ?_ e⟩
    change w (((r : K') : Ω) * (x : Ω)) * w c ^ p ≤ _
    rw [map_mul]
    exact mul_le_mul' (mul_le_of_le_one_left zero_le r.2) le_rfl

def ExistsDerivation (p : ℕ) : Prop :=
  ∀ (K K' : IntermediateField k Ω) (b : Ω) (hb : w b ≤ 1), KummerExtension.IsKummer w p p K b → K' = KummerExtension.extension K b →
    ∃ dd : IsAdmissibleExtension w K' →+ (K' ⧸ ideal w p K K' b hb),
      (∀ x y, dd (x * y) = x • dd y + y • dd x) ∧ (∀ x : IsAdmissibleExtension w K', ((x : K') : Ω) ∈ K → dd x = 0) ∧
      ∀ x : IsAdmissibleExtension w K', ((x : K') : Ω) = b → dd x = Submodule.Quotient.mk 1

def ReductionToSemistableReductionMixedChar (p : ℕ) : Prop :=
  ∀ (K : IntermediateField k Ω) (π : valuationRingOfClosure (k := k) w) (a : IsAdmissibleExtension w K) (b : Ω), w (p : Ω) ≤ w (algebraMap k Ω π) → b ^ p = ((a : K) : Ω) →
    KummerExtension.IsKummer w p p K b → FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w (KummerExtension.extension K b)) (fun _ => rfl) →
    (letI := closureAlgebra w K
     ∃ ω : Ω[IsAdmissibleExtension w K⁄valuationRingOfClosure (k := k) w], KaehlerDifferential.D (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) a = π • ω) →
    ∃ h c, KummerExtension.IsKummerPair w K b h c ∧ w c ^ p ≤ w (algebraMap k Ω π)

def ofSemistableReductionMixedChar (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  KummerExtension.standardPresentation k Ω w p → (∀ K : IntermediateField k Ω, FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)) →
    ∀ K : IntermediateField k Ω, FormalSmoothness.FlatnessCondition p (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)

def restrictMap : Prop := SemistableReductionMixedChar.{u} fun p k _ Ω _ _ w => ofSemistableReductionMixedChar k Ω w p

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction
