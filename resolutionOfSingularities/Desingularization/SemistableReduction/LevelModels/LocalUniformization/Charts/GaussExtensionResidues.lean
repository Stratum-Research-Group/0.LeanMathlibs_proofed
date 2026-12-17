import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogValueSpan
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {K : IntermediateField k Ω} {a : Ω}

theorem aeval_eq_sum_range (P : K[X]) :
    aeval a P = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : Ω) * a ^ i := by
  rw [Polynomial.aeval_eq_sum_range]; rfl

theorem exists_dominant_coeff_valuation_aeval_eq (hG : IsGaussVariable w K a) {P : K[X]} (hP : P ≠ 0) :
    ∃ d, P.coeff d ≠ 0 ∧ (∀ i, w (P.coeff i : Ω) * w a ^ i ≤ w (P.coeff d : Ω) * w a ^ d) ∧
      w (aeval a P) = w (P.coeff d : Ω) * w a ^ d := by
  classical
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun i => w (P.coeff i : Ω) * w a ^ i)
    (nonempty_support_iff.2 hP)
  have hall : ∀ i, w (P.coeff i : Ω) * w a ^ i ≤ w (P.coeff d : Ω) * w a ^ d := by
    intro i
    by_cases hi : i ∈ P.support
    · exact hmax i hi
    · rw [notMem_support_iff.1 hi]; simp
  refine ⟨d, mem_support_iff.1 hd, hall, le_antisymm ?_ ?_⟩
  · rw [aeval_eq_sum_range]
    refine Valuation.map_sum_le w fun i _ => ?_
    rw [map_mul, map_pow]; exact hall i
  · have := hG.2 (P.map (algebraMap K Ω)) (fun i => by rw [coeff_map]; exact (P.coeff i).2) d
    rwa [coeff_map, eval_map_algebraMap] at this

theorem transcendental_of_isGaussVariable (hG : IsGaussVariable w K a) : Transcendental K a := by
  rintro ⟨P, hP, h0⟩
  obtain ⟨d, hd, -, he⟩ := exists_dominant_coeff_valuation_aeval_eq hG hP
  rw [h0, map_zero] at he
  have h1 : w (P.coeff d : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 (by exact_mod_cast hd)
  have h2 : w a ^ d ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hG.1)
  exact mul_ne_zero h1 h2 he.symm

theorem exists_eq_aeval_div_aeval_of_mem_sup {f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    ∃ r s : K[X], f = aeval a r / aeval a s := by
  have hle : (K ⊔ k⟮a⟯ : IntermediateField k Ω) ≤
      (IntermediateField.adjoin K ({a} : Set Ω)).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · exact (IntermediateField.adjoin K ({a} : Set Ω)).algebraMap_mem ⟨x, hx⟩
    · rw [IntermediateField.adjoin_simple_le_iff]; exact mem_adjoin_simple_self K a
  exact (IntermediateField.mem_adjoin_simple_iff K f).1 (hle hf)

theorem exists_valuation_eq_mul_zpow_of_mem_sup (hG : IsGaussVariable w K a) {f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) (hf0 : f ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ n : ℤ, w f = w h * w a ^ n := by
  obtain ⟨r, s, rfl⟩ := exists_eq_aeval_div_aeval_of_mem_sup hf
  have hs : aeval a s ≠ 0 := fun h => hf0 (by rw [h, div_zero])
  have hr : aeval a r ≠ 0 := fun h => hf0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨d, hd, -, he⟩ := exists_dominant_coeff_valuation_aeval_eq hG hr0
  obtain ⟨d', hd', -, he'⟩ := exists_dominant_coeff_valuation_aeval_eq hG hs0
  have hg : (r.coeff d : Ω) ≠ 0 := by exact_mod_cast hd
  have hg' : (s.coeff d' : Ω) ≠ 0 := by exact_mod_cast hd'
  have ha : w a ≠ 0 := (Valuation.ne_zero_iff w).2 hG.1
  refine ⟨(r.coeff d : Ω) / (s.coeff d' : Ω), div_mem (r.coeff d).2 (s.coeff d').2, div_ne_zero hg hg',
    (d : ℤ) - d', ?_⟩
  rw [map_div₀, map_div₀, he, he', zpow_sub₀ ha, zpow_natCast, zpow_natCast]
  field_simp
end

section
variable {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ) (F : Subfield κ)

def HasResidueIn (f : Ω) : Prop := ∃ hf : w f ≤ 1, ρ ⟨f, hf⟩ ∈ F

variable {ρ F}

theorem hasResidueIn_of_lt_one (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) {f : Ω} (hf : w f < 1) : HasResidueIn ρ F f :=
  ⟨hf.le, by rw [(hρ ⟨f, hf.le⟩).2 hf]; exact zero_mem F⟩

theorem hasResidueIn_zero (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) : HasResidueIn ρ F 0 :=
  hasResidueIn_of_lt_one hρ (by simp)

theorem hasResidueIn_add {f g : Ω} (hf : HasResidueIn ρ F f) (hg : HasResidueIn ρ F g) : HasResidueIn ρ F (f + g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨(w.map_add f g).trans (max_le hf1 hg1), ?_⟩
  have : (⟨f + g, (w.map_add f g).trans (max_le hf1 hg1)⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) = ⟨f, hf1⟩ + ⟨g, hg1⟩ := rfl
  rw [this, map_add]; exact add_mem hf2 hg2

theorem hasResidueIn_mul {f g : Ω} (hf : HasResidueIn ρ F f) (hg : HasResidueIn ρ F g) : HasResidueIn ρ F (f * g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  have h1 : w (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' hf1 hg1
  refine ⟨h1, ?_⟩
  have : (⟨f * g, h1⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) = ⟨f, hf1⟩ * ⟨g, hg1⟩ := rfl
  rw [this, map_mul]; exact mul_mem hf2 hg2

theorem hasResidueIn_sum (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) {ι : Type*} (s : Finset ι) {f : ι → Ω}
    (h : ∀ i ∈ s, HasResidueIn ρ F (f i)) : HasResidueIn ρ F (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasResidueIn_zero hρ
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hasResidueIn_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasResidueIn_inv {f : Ω} (hf : HasResidueIn ρ F f) (h1 : w f = 1) : HasResidueIn ρ F f⁻¹ := by
  obtain ⟨hf1, hf2⟩ := hf
  have hf0 : f ≠ 0 := fun h => by simp [h] at h1
  have hi : w f⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
  refine ⟨hi, ?_⟩
  have e : (⟨f⁻¹, hi⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) * ⟨f, hf1⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hf0)
  have e2 : ρ ⟨f⁻¹, hi⟩ * ρ ⟨f, hf1⟩ = 1 := by rw [← map_mul, e, map_one]
  rw [eq_inv_of_mul_eq_one_left e2]
  exact inv_mem hf2

variable {K : IntermediateField k Ω} {a : Ω}

theorem exists_dominant_coeff_hasResidueIn_div (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) (hG : IsGaussVariable w K a)
    (H : ∀ n : ℤ, ∀ h ∈ K, h ≠ 0 → w a ^ n = w h → HasResidueIn ρ F (a ^ n / h)) {P : K[X]} (hP : P ≠ 0) :
    ∃ d, (P.coeff d : Ω) ≠ 0 ∧ w (aeval a P) = w (P.coeff d : Ω) * w a ^ d ∧
      HasResidueIn ρ F (aeval a P / ((P.coeff d : Ω) * a ^ d)) := by
  obtain ⟨d, hd, hall, he⟩ := exists_dominant_coeff_valuation_aeval_eq hG hP
  have hg : (P.coeff d : Ω) ≠ 0 := by exact_mod_cast hd
  have ha : a ≠ 0 := hG.1
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hden : w (P.coeff d : Ω) * w a ^ d ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff w).2 hg) (pow_ne_zero _ hwa)
  refine ⟨d, hg, he, ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_div]
  refine hasResidueIn_sum hρ _ fun i _ => ?_
  set c : Ω := (P.coeff i : Ω)
  set g : Ω := (P.coeff d : Ω)
  by_cases hc : c = 0
  · rw [hc, zero_mul, zero_div]; exact hasResidueIn_zero hρ
  have hφ : w (c * a ^ i / (g * a ^ d)) = w c * w a ^ i / (w g * w a ^ d) := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow]
  rcases (div_le_one_of_le₀ (hall i) zero_le : w c * w a ^ i / (w g * w a ^ d) ≤ 1).lt_or_eq with hlt | heq
  · exact hasResidueIn_of_lt_one hρ (hφ ▸ hlt)
  have heq' : w c * w a ^ i = w g * w a ^ d := (div_eq_one_iff_eq hden).1 heq
  have hcK : g / c ∈ K := div_mem (P.coeff d).2 (P.coeff i).2
  have hv : w a ^ ((i : ℤ) - d) = w (g / c) := by
    rw [zpow_sub₀ hwa, zpow_natCast, zpow_natCast, map_div₀,
      div_eq_div_iff (pow_ne_zero _ hwa) ((Valuation.ne_zero_iff w).2 hc), mul_comm]
    exact heq'
  have := H ((i : ℤ) - d) (g / c) hcK (div_ne_zero hg hc) hv
  convert this using 1
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast]
  field_simp

theorem hasResidueIn_of_mem_sup_of_valuation_eq_one (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) (hG : IsGaussVariable w K a)
    (H : ∀ n : ℤ, ∀ h ∈ K, h ≠ 0 → w a ^ n = w h → HasResidueIn ρ F (a ^ n / h))
    {f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) (h1 : w f = 1) : HasResidueIn ρ F f := by
  have hf0 : f ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨r, s, rfl⟩ := exists_eq_aeval_div_aeval_of_mem_sup hf
  have hs : aeval a s ≠ 0 := fun h => hf0 (by rw [h, div_zero])
  have hr : aeval a r ≠ 0 := fun h => hf0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨d, hg, he, hA⟩ := exists_dominant_coeff_hasResidueIn_div hρ hG H hr0
  obtain ⟨d', hg', he', hB⟩ := exists_dominant_coeff_hasResidueIn_div hρ hG H hs0
  set g : Ω := (r.coeff d : Ω)
  set g' : Ω := (s.coeff d' : Ω)
  have ha : a ≠ 0 := hG.1
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hB1 : w (aeval a s / (g' * a ^ d')) = 1 := by
    rw [map_div₀, map_mul, map_pow, he']
    exact div_self (mul_ne_zero ((Valuation.ne_zero_iff w).2 hg') (pow_ne_zero _ hwa))
  have hv : w a ^ ((d : ℤ) - d') = w (g' / g) := by
    have e1 : w (aeval a r) = w (aeval a s) := by
      rw [map_div₀] at h1; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hs)).1 h1
    rw [he, he'] at e1
    rw [zpow_sub₀ hwa, zpow_natCast, zpow_natCast, map_div₀,
      div_eq_div_iff (pow_ne_zero _ hwa) ((Valuation.ne_zero_iff w).2 hg)]
    rw [mul_comm] at e1; rw [e1, mul_comm]
  have hu := H ((d : ℤ) - d') (g' / g) (div_mem (s.coeff d').2 (r.coeff d).2) (div_ne_zero hg' hg) hv
  have key : aeval a r / aeval a s =
      aeval a r / (g * a ^ d) * (aeval a s / (g' * a ^ d'))⁻¹ * (a ^ ((d : ℤ) - d') / (g' / g)) := by
    rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast]
    field_simp
  rw [key]
  exact hasResidueIn_mul (hasResidueIn_mul hA (hasResidueIn_inv hB hB1)) hu
end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
