import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.LocalizationAtCenter
open Polynomial IsLocalRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

variable {O : Type*} [CommRing O] {Ω : Type u} [Field Ω] [Algebra O Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 800000 in
theorem maximalIdeal_induction_of_isUnramifiedAt {R : Type*} [CommRing R] (A : Subalgebra O Ω) (hA : ∀ f ∈ A, w f ≤ 1)
    [Algebra R A] [Algebra.FiniteType R A] (ρ : R →+* Ω)
    (hρ : ∀ a, ((algebraMap R A a : A) : Ω) = ρ a)
    (hU : Algebra.IsUnramifiedAt R (centerIdeal A hA))
    (P : Ω → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ c ∈ localizationAtCenter w A, ∀ a, P a → P (c * a))
    (hgen : ∀ z : R, w (ρ z) < 1 → P (ρ z)) : ∀ f ∈ localizationAtCenter w A, w f < 1 → P f := by
  intro f hf hf1
  set q := centerIdeal A hA
  set p := q.under R
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have hφR : ∀ r : R, liftLocalizationAtCenter A hA (algebraMap R (Localization.AtPrime q) r) = ρ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime q), liftLocalizationAtCenter_algebraMap, hρ]
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq R p q).1 hU).2
  obtain ⟨y, rfl⟩ := exists_liftLocalizationAtCenter_eq (hA := hA) hf
  have hy : y ∈ p.map (algebraMap R (Localization.AtPrime q)) := by
    rw [hmap]
    exact (mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one (hA := hA) y).2 hf1
  clear hf hf1
  refine Submodule.span_induction (p := fun y _ => P (liftLocalizationAtCenter A hA y)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨z, hz, rfl⟩
    rw [hφR]
    refine hgen z ?_
    rw [← hρ]
    exact hz
  · rw [map_zero]
    exact h0
  · intro a b _ _ ha hb
    rw [map_add]
    exact hadd _ _ ha hb
  · intro c a _ ha
    rw [smul_eq_mul, map_mul]
    exact hmul _ (liftLocalizationAtCenter_mem_localizationAtCenter c) _ ha

end Desingularization.SemistableReduction.LevelSubrings
