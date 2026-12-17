import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussVariableBounds
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem zpow_mem_of_inv_mem {R : Subalgebra k Ω} {e : Ω} (he : e ∈ R) (hi : e⁻¹ ∈ R) (n : ℤ) : e ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem he _
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hi _

theorem isMonomial_and_isAdaptedMonomial_of_basis {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (ha : a ≠ 0)
    {r' cP : ℕ} (b : Module.Basis (Fin r' ⊕ Fin cP) ℤ (Option (Fin C.r) → ℤ))
    (hmon : ∀ α, laurentMonomial (optionFrame C a) α = laurentMonomial (fun q => laurentMonomial (optionFrame C a) (b q)) (b.repr α))
    (heq1 : ∀ l, w (laurentMonomial (optionFrame C a) (b (.inr l))) = 1)
    (hzero : ∀ α, w (laurentMonomial (optionFrame C a) α) = 1 → ∀ j, b.repr α (.inl j) = 0)
    (T : Set Ω) (hR : C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k T)) (hT : ∀ z ∈ T, ∃ α, z = laurentMonomial (optionFrame C a) α)
    (hζR : ∀ l, laurentMonomial (optionFrame C a) (b (.inr l)) ∈ C'.R)
    {c' : ℕ} {y' : Fin c' → Ω} (hxy : C'.HasParams (fun j => laurentMonomial (optionFrame C a) (b (.inl j))) y') :
    (∀ α, C'.IsMonomial (laurentMonomial (optionFrame C a) α)) ∧
    (∀ α, (w (laurentMonomial (optionFrame C a) α) < 1 → ∀ j, 0 < b.repr α (.inl j)) → C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a) α)) ∧
    C.R ≤ C'.R ∧
    (∀ A, C.HasMonomialDenominators A → ∀ f ∈ C'.R, C'.HasMonomialDenIn (A ⊔ Algebra.adjoin k {a}) f) := by
  classical
  set u := optionFrame C a with hu
  have hu0 := optionFrame_ne_zero C ha
  set x' : Fin r' → Ω := fun j => laurentMonomial u (b (.inl j)) with hx'
  set ζ : Fin cP → Ω := fun l => laurentMonomial u (b (.inr l)) with hζ
  set ε : (Option (Fin C.r) → ℤ) → Ω := fun α => ∏ l, ζ l ^ b.repr α (.inr l) with hε
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => laurentMonomial_ne_zero hu0 _
  have hx'R : ∀ j, x' j ∈ C'.R := by
    obtain ⟨hr, -, hx, -⟩ := hxy
    intro j
    have := (C'.x_mem (Fin.cast hr.symm j)).1
    rwa [hx, Fin.cast_cast, Fin.cast_eq_self] at this
  have hεR : ∀ α, ε α ∈ C'.R := fun α => prod_mem fun l _ =>
    zpow_mem_of_inv_mem (hζR l) (C'.inv_mem (hζR l) (heq1 l)) _
  have hε1 : ∀ α, w (ε α) = 1 := fun α => by
    simp only [ε, map_prod, map_zpow₀]
    exact Finset.prod_eq_one fun l _ => by rw [heq1 l, one_zpow]
  have hdec : ∀ α, laurentMonomial u α = laurentMonomial x' (fun j => b.repr α (.inl j)) * ε α := by
    intro α
    rw [hmon α]
    simp only [laurentMonomial, Fintype.prod_sum_type]
    rfl
  have hmono : ∀ α, C'.IsMonomial (laurentMonomial u α) := fun α =>
    (hxy.isMonomial_iff).2 ⟨ε α, hεR α, hε1 α, _, by rw [hdec, mul_comm]⟩
  have hCR : C.R ≤ C'.R := by rw [hR]; exact le_sup_left.trans (le_centerSubalgebra _)
  refine ⟨hmono, fun α hα => ⟨hmono α, fun h1 => ?_, fun h1 => ?_⟩, hCR, fun A hA f hf => ?_⟩
  · rcases h1.lt_or_eq with h1 | h1
    · rw [hdec]
      exact mul_mem (Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hx'R fun j => (hα h1 j).le) (hεR α)
    · have h0 := hzero α h1
      rw [hdec]
      have : laurentMonomial x' (fun j => b.repr α (.inl j)) = 1 := by simp [laurentMonomial, h0]
      rw [this, one_mul]; exact hεR α
  · rw [hxy.isMultipleOfFullMonomial_iff]
    have hp := hα h1
    have e : laurentMonomial x' (fun j => b.repr α (.inl j)) =
        laurentMonomial x' (fun j => b.repr α (.inl j) - 1) * ∏ j, x' j := by
      have : (fun j => b.repr α (.inl j)) = (fun j => b.repr α (.inl j) - 1) + (fun _ => 1) := by
        funext j; simp
      rw [this, laurentMonomial_add hx'0]
      congr 1
      simp [laurentMonomial]
    have hne : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx'0 j
    rw [hdec, e, mul_assoc, mul_comm (∏ j, x' j), ← mul_assoc, mul_div_assoc, div_self hne, mul_one]
    exact mul_mem (Desingularization.LogResolution.LocalMonomialization.laurentMonomial_mem hx'R fun j => by have := hp j; omega) (hεR α)
  · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn (A ⊔ Algebra.adjoin k {a})
    have humono : ∀ o, C'.IsMonomial (u o) := fun o => by
      have := hmono (Pi.single o 1); rwa [laurentMonomial_single] at this
    have hCD : ∀ f ∈ C.R, f ∈ D := fun f hf => (hD f).2
      (ValuationChart.HasMonomialDenIn.of_le (C := C) hCR (fun i => humono (some i)) le_sup_left (hA.2 f hf))
    have huD : ∀ o, u o ∈ D := fun o => by
      cases o
      · exact hAD ((le_sup_right : Algebra.adjoin k {a} ≤ _) (Algebra.subset_adjoin rfl))
      · exact hCD _ (C.x_mem _).1
    have hzp : ∀ o (n : ℤ), u o ^ n ∈ D := by
      intro o n
      rcases n with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem (huD o) _
      · rw [zpow_negSucc, inv_eq_one_div]
        exact (hD _).2 (ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (one_mem _))
          ((hD _).1 (pow_mem (huD o) _)) ((humono o).pow _))
    have hmonD : ∀ α, laurentMonomial u α ∈ D := fun α => prod_mem fun o _ => hzp o (α o)
    have hle : C.R ⊔ Algebra.adjoin k T ≤ D := by
      refine sup_le hCD (Algebra.adjoin_le ?_)
      intro z hz
      obtain ⟨α, rfl⟩ := hT z hz
      exact hmonD α
    have hBR : C.R ⊔ Algebra.adjoin k T ≤ C'.R := by rw [hR]; exact le_centerSubalgebra _
    rw [hR] at hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
    exact ValuationChart.HasMonomialDenIn.div ((hD g).1 (hle hg)) ((hD h).1 (hle hh)) (C'.isMonomial_of_valuation_eq_one (hBR hh) hh1)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
