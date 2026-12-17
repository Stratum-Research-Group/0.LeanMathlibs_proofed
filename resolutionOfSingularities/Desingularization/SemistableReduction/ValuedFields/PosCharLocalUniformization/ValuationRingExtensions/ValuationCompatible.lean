import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.HenselizationCompatible
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ShapeIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def ValuationCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (F : IntermediateField C Ω), IsSemistableShape w C x W θ → (F : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      ∀ a ∈ F, a ≠ 0 → ∃ (γ : C) (β : Fin r → ℤ), γ ≠ 0 ∧ w a = w (γ : Ω) * ∏ i, w (x i) ^ β i

def NormalizationCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s N : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω)
    (θ' : Ω) (F F' : IntermediateField C Ω), IsSemistableShape w C x W θ → IsTamelyRamified p N w C x W θ x' θ' →
      (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') →
      ∀ c : Fin (minpoly F θ').natDegree → Ω, (∀ j, c j ∈ F) →
        w (∑ j, c j * θ' ^ (j : ℕ)) = Finset.univ.sup fun j => w (c j)

theorem extension_of_valueGroup (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    ValuationCompatible p w C := by
  intro hp hS r s x W θ F hsh hF a ha ha0
  have ha' : a ∈ henselization w (grothendieckGroup C x W θ) := by rw [← hF]; exact ha
  have hpos : 0 < w a := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 ha0)
  obtain ⟨b, hb, hab⟩ := ha'.2 (w a) hpos
  have hwb : w b = w a :=
    Valuation.map_eq_of_sub_lt w (x := a) (y := b) (by rw [Valuation.map_sub_swap]; exact hab)
  have hb0 : b ≠ 0 := fun h => by rw [h, map_zero] at hwb; exact hpos.ne hwb
  obtain ⟨γ, β, hγ, hval⟩ := hsh.2.2.2.1 b hb hb0
  exact ⟨γ, β, hγ, hwb ▸ hval⟩

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_sum_eq_sup_of_distinct {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → Ω)
    (hd : ∀ a b, t a ≠ 0 → t b ≠ 0 → w (t a) = w (t b) → a = b) :
    w (∑ a, t a) = Finset.univ.sup fun a => w (t a) := by
  by_cases h0 : ∀ a, t a = 0
  · rw [Finset.sum_eq_zero fun a _ => h0 a, map_zero]
    exact (le_antisymm (Finset.sup_le fun a _ => by simp [h0 a]) zero_le).symm
  push Not at h0
  obtain ⟨a1, ha1⟩ := h0
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨a1, Finset.mem_univ _⟩
  obtain ⟨a0, -, ha0⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun a => w (t a)
  have hM : 0 < w (t a0) := by
    rw [← ha0]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 ((w.ne_zero_iff).2 ha1))
      (Finset.le_sup (f := fun a => w (t a)) (Finset.mem_univ a1))
  have ht0 : t a0 ≠ 0 := (w.ne_zero_iff).1 hM.ne'
  have hrest : w (∑ a ∈ Finset.univ.erase a0, t a) < w (t a0) := by
    refine w.map_sum_lt hM.ne' fun a ha => ?_
    by_cases hta : t a = 0
    · rw [hta, map_zero]; exact hM
    · refine lt_of_le_of_ne (ha0 ▸ Finset.le_sup (f := fun a => w (t a)) (Finset.mem_univ a))
        fun he => ?_
      exact Finset.ne_of_mem_erase ha (hd a a0 hta ht0 he)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), Valuation.map_add_eq_of_lt_left w hrest, ha0]

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
