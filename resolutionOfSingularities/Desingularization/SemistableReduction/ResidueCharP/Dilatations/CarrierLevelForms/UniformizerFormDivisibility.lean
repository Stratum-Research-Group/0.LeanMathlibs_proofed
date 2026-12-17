import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NoetherianPowerMultiples
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PhiEqTopConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationOverPerfectField
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def NonUnitIdealLeSpanHIdealsOfPhiEqTop (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ D : MonomialData L, D.IsAdmissible ξ → ∀ R ∈ Y, R ≤ ξ → (1 : L.FormField) ∈ φ R →
      Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (⋃ k, monomialMultipleIdeal L ξ (D.generatorMonomial k) R)

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {R ξ : Subalgebra L.valuation.integer L.FormField}

theorem prod_mem_prod {ι : Type} (s : Finset ι) {N : ι → Submodule R L.FormField} {x : ι → L.FormField} (h : ∀ i ∈ s, x i ∈ N i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, N i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem dvd_pow_uniformizerForm_mul {y y' : L.FormField} (h : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * y) (h' : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * y') : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * (y * y') := by
  obtain ⟨n, c, hc, e⟩ := h
  obtain ⟨n', c', hc', e'⟩ := h'
  exact ⟨n + n', c * c', mul_mem hc hc', by rw [pow_add, e, e']; ring⟩

theorem dvd_pow_uniformizerForm_one : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * 1 := ⟨0, 1, one_mem _, by simp⟩

theorem dvd_pow_uniformizerForm_pow {y : L.FormField} (h : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * y) : ∀ m : ℕ, ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * y ^ m
  | 0 => by rw [pow_zero]; exact dvd_pow_uniformizerForm_one
  | m + 1 => by rw [pow_succ]; exact dvd_pow_uniformizerForm_mul (dvd_pow_uniformizerForm_pow h m) h

theorem dvd_pow_uniformizerForm_prod {ι : Type} (s : Finset ι) {y : ι → L.FormField} (h : ∀ i ∈ s, ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * y i) : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact dvd_pow_uniformizerForm_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact dvd_pow_uniformizerForm_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem uniformizerForm_pow_dvd_pow_uniformizerForm (m : ℕ) : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * L.uniformizerForm ^ m := ⟨m, 1, one_mem _, by rw [one_mul]⟩

theorem mem_monomialsAtPoint_of_dvd_pow_uniformizerForm {r : L.FormField} (hr : r ∈ R) (h : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * r) : r ∈ monomialsAtPoint L R := by
  obtain ⟨n, c, hc, e⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at e
    exact pow_ne_zero n (uniformizerForm_ne_zero L) e
  refine ⟨hr, hr0, fun f hf => ?_⟩
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hf
  refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem c'.2 (uniformizerForm_mem L R), n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨(c' : L.FormField) ^ n * c, mul_mem (pow_mem c'.2 n) hc⟩, ?_⟩
  rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_pow, e]; ring

theorem forall_mem_of_generator_mem_of_isCut (hcut : IsCut L ξ R) {m x H : L.FormField} {𝔥 : Set L.FormField} (h𝔥R : 𝔥 ⊆ R) (h𝔥 : 𝔥 = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {m}) (hm : IsUnitIn ξ (m / x)) (hH : H ∈ 𝔥) (hHu : IsUnitIn ξ (H / x))
    (hdv : ∃ n : ℕ, ∃ c ∈ R, L.uniformizerForm ^ n = c * H) (𝔓 : Submodule R L.FormField) (hP : H ∈ 𝔓) : ∀ f ∈ 𝔥, f ∈ 𝔓 := by
  have hm0 : m ≠ 0 := fun h0 => hm.2.1 (by rw [h0, zero_div])
  have hx0 : x ≠ 0 := fun h0 => hm.2.1 (by rw [h0, div_zero])
  have hmR : m ∈ R := h𝔥R (by rw [h𝔥]; exact subset_span rfl)
  rw [h𝔥] at hH
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hH
  have hr' : (r : L.FormField) * m = H := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
  have hrm : (r : L.FormField) ∈ monomialsAtPoint L R := by
    refine mem_monomialsAtPoint_of_dvd_pow_uniformizerForm r.2 ?_
    obtain ⟨n, c, hc, e⟩ := hdv
    exact ⟨n, c * m, mul_mem hc hmR, by rw [e, ← hr']; ring⟩
  have hrξ : IsUnitIn ξ (r : L.FormField) := by
    have : (r : L.FormField) = H / x * (m / x)⁻¹ := by rw [← hr']; field_simp
    rw [this]; exact IsUnitIn.mul hHu (IsUnitIn.inv hm)
  have hru : IsUnitIn R (r : L.FormField) := by
    by_contra hn
    exact (hcut _ hrm hn).2 hrξ
  intro f hf
  rw [h𝔥] at hf
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
  have : f = (⟨(c : L.FormField) * (r : L.FormField)⁻¹, mul_mem c.2 hru.2.2⟩ : R) • H := by
    rw [← hc, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, ← hr']
    have := hru.2.1
    field_simp
  rw [this]
  exact Submodule.smul_mem _ _ hP
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
