import Desingularization.LogResolution.StableChartRefinement.TranslationCoeffUniqueness
open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
namespace TranslationSeries

noncomputable def translationSeries {G F : IntermediateField k Ω} (h : G ≤ F) (A : FormalFlow F) : G →+* PowerSeries Ω :=
  (PowerSeries.map F.val.toRingHom).comp (A.τ.toRingHom.comp (inclusion h).toRingHom)

lemma coeff_translationSeries {G F : IntermediateField k Ω} (h : G ≤ F) (A : FormalFlow F) (f : G) (e : ℕ) :
    PowerSeries.coeff e (translationSeries h A f) = A.coeff e (inclusion h f) := by
  simp [translationSeries, FormalFlow.coeff, axisCoeff, PowerSeries.coeff_map]

lemma translationSeries_eq_iff {G F₁ F₂ : IntermediateField k Ω} (h₁ : G ≤ F₁) (h₂ : G ≤ F₂) (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂)
    (f : G) : translationSeries h₁ A₁ f = translationSeries h₂ A₂ f ↔ ∀ e, A₁.coeff e (inclusion h₁ f) = A₂.coeff e (inclusion h₂ f) := by
  rw [PowerSeries.ext_iff]; simp only [coeff_translationSeries]

noncomputable def agreementField (L G F₁ F₂ : IntermediateField k Ω) (hLG : L ≤ G) (h₁ : G ≤ F₁) (h₂ : G ≤ F₂)
    (A₁ : FormalFlow F₁) (A₂ : FormalFlow F₂) (hL : ∀ f : G, (f : Ω) ∈ L → translationSeries h₁ A₁ f = translationSeries h₂ A₂ f) :
    IntermediateField k Ω where
  carrier := {x | ∃ hx : x ∈ G, translationSeries h₁ A₁ ⟨x, hx⟩ = translationSeries h₂ A₂ ⟨x, hx⟩}
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨G.mul_mem ha hb, ?_⟩
    have : (⟨a * b, G.mul_mem ha hb⟩ : G) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul, map_mul, ea, eb]
  one_mem' := by
    refine ⟨G.one_mem, ?_⟩
    have : (⟨1, G.one_mem⟩ : G) = 1 := rfl
    rw [this, map_one, map_one]
  add_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨G.add_mem ha hb, ?_⟩
    have : (⟨a + b, G.add_mem ha hb⟩ : G) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, map_add, ea, eb]
  zero_mem' := by
    refine ⟨G.zero_mem, ?_⟩
    have : (⟨0, G.zero_mem⟩ : G) = 0 := rfl
    rw [this, map_zero, map_zero]
  algebraMap_mem' := fun c => ⟨hLG (L.algebraMap_mem c), hL _ (L.algebraMap_mem c)⟩
  inv_mem' := by
    rintro x ⟨hx, ex⟩
    refine ⟨G.inv_mem hx, ?_⟩
    set y : G := ⟨x, hx⟩ with hy
    have : (⟨x⁻¹, G.inv_mem hx⟩ : G) = y⁻¹ := Subtype.ext (by simp [y])
    rw [this]
    by_cases h0 : y = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    have u : y * y⁻¹ = 1 := mul_inv_cancel₀ h0
    have u' : y⁻¹ * y = 1 := inv_mul_cancel₀ h0
    calc translationSeries h₁ A₁ y⁻¹ = translationSeries h₁ A₁ y⁻¹ * (translationSeries h₂ A₂ y * translationSeries h₂ A₂ y⁻¹) := by
            rw [← map_mul, u, map_one, mul_one]
      _ = (translationSeries h₁ A₁ y⁻¹ * translationSeries h₁ A₁ y) * translationSeries h₂ A₂ y⁻¹ := by rw [← ex]; ring
      _ = translationSeries h₂ A₂ y⁻¹ := by rw [← map_mul, u', map_one, one_mul]

end TranslationSeries

open Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc.TranslationSeries in
theorem translationCoeffsUniqueOnAdjoin : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω) := by
  intro L G F₁ F₂ m b hG h₁ h₂ A₁ A₂ hL hb f e
  have hLG : L ≤ G := hG ▸ le_sup_left
  have hL' : ∀ f : G, (f : Ω) ∈ L → translationSeries h₁ A₁ f = translationSeries h₂ A₂ f := fun f hf =>
    (translationSeries_eq_iff h₁ h₂ A₁ A₂ f).2 (fun e => hL f e hf)
  have hle : G ≤ agreementField L G F₁ F₂ hLG h₁ h₂ A₁ A₂ hL' := by
    refine hG.le.trans (sup_le (fun x hx => ⟨hLG hx, hL' ⟨x, hLG hx⟩ hx⟩) ?_)
    rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨i, rfl⟩
    have hxG : b i ∈ G := hG ▸ (le_sup_right : adjoin k (Set.range b) ≤ adjoinTuple L b) (subset_adjoin k _ ⟨i, rfl⟩)
    refine ⟨hxG, ?_⟩
    obtain ⟨e1, e2⟩ := hb ⟨b i, hxG⟩ ⟨i, rfl⟩
    rw [PowerSeries.ext_iff]
    intro n
    rw [coeff_translationSeries, coeff_translationSeries, FormalFlow.coeff, FormalFlow.coeff, axisCoeff, axisCoeff, e1, e2]
    simp only [PowerSeries.coeff_C]
    split_ifs <;> simp
  obtain ⟨_, hf⟩ := hle f.2
  exact (translationSeries_eq_iff h₁ h₂ A₁ A₂ f).1 hf e

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
