import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
open scoped NNReal IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def valuationClosure (S : Subfield Ω) : Subfield Ω where
  carrier := {x | ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ S, w (x - y) < ε}
  zero_mem' := fun ε hε => ⟨0, S.zero_mem, by simpa using hε⟩
  one_mem' := fun ε hε => ⟨1, S.one_mem, by simpa using hε⟩
  add_mem' := by
    intro x x' hx hx' ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    obtain ⟨y', hy', h2⟩ := hx' ε hε
    refine ⟨y + y', S.add_mem hy hy', ?_⟩
    have : x + x' - (y + y') = (x - y) + (x' - y') := by ring
    rw [this]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    refine ⟨-y, S.neg_mem hy, ?_⟩
    have : -x - -y = -(x - y) := by ring
    rw [this, Valuation.map_neg]; exact h1
  mul_mem' := by
    intro x x' hx hx' ε hε
    set M : ℝ≥0 := max (max (w x) (w x')) 1
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    set δ := ε / M
    have hδ : 0 < δ := div_pos hε hM
    obtain ⟨y, hy, h1⟩ := hx δ hδ
    obtain ⟨y', hy', h2⟩ := hx' (min δ 1) (lt_min hδ one_pos)
    refine ⟨y * y', S.mul_mem hy hy', ?_⟩
    have e : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
    have hy'M : w y' ≤ M := by
      have : y' = x' - (x' - y') := by ring
      rw [this]
      refine (Valuation.map_sub w _ _).trans (max_le ((le_max_right _ _).trans (le_max_left _ _)) ?_)
      exact (lt_of_lt_of_le h2 (min_le_right _ _)).le.trans (le_max_right _ _)
    have hxM : w x ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hε' : δ * M = ε := div_mul_cancel₀ ε hM.ne'
    rw [e]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc w x * w (x' - y') ≤ M * w (x' - y') := mul_le_mul' hxM le_rfl
        _ < M * δ := mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (min_le_left _ _)) hM
        _ = ε := by rw [mul_comm]; exact hε'
    · rw [map_mul]
      calc w (x - y) * w y' ≤ w (x - y) * M := mul_le_mul' le_rfl hy'M
        _ < δ * M := mul_lt_mul_of_pos_right h1 hM
        _ = ε := hε'
  inv_mem' := by
    intro x hx ε hε
    by_cases hx0 : x = 0
    · exact ⟨0, S.zero_mem, by simpa [hx0] using hε⟩
    set a := w x
    have ha : 0 < a := by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hx0
    obtain ⟨y, hy, h1⟩ := hx (min a (ε * a * a)) (lt_min ha (by positivity))
    have hya : w y = a := by
      have h2 : w (-(x - y)) < w x := by rw [Valuation.map_neg]; exact lt_of_lt_of_le h1 (min_le_left _ _)
      have := Valuation.map_add_eq_of_lt_left w (x := x) (y := -(x - y)) h2
      simpa using this
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hya; exact ha.ne' hya.symm
    refine ⟨y⁻¹, S.inv_mem hy, ?_⟩
    have e : x⁻¹ - y⁻¹ = (y - x) * x⁻¹ * y⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hya, ← Valuation.map_neg, neg_sub]
    have h3 : w (x - y) < ε * a * a := lt_of_lt_of_le h1 (min_le_right _ _)
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    rwa [← mul_assoc]

variable {w}

theorem inValuationClosure_sup_adjoin {κ κ' : Subfield Ω} (L : IntermediateField κ Ω) (l : IntermediateField κ' Ω) {W : Ω}
    (hW : W ∈ L) (hl : ThickLocalUniformization.InValuationClosure w (l : Set Ω) (L : Set Ω)) :
    ThickLocalUniformization.InValuationClosure w ((l ⊔ κ'⟮W⟯ : IntermediateField κ' Ω) : Set Ω) (L : Set Ω) := by
  have hκ : ∀ x : κ', algebraMap κ' Ω x ∈ valuationClosure w L.toSubfield := fun x =>
    hl _ (l.algebraMap_mem x)
  let C : IntermediateField κ' Ω := (valuationClosure w L.toSubfield).toIntermediateField hκ
  have hle : l ⊔ κ'⟮W⟯ ≤ C := by
    refine sup_le (fun x hx => hl x hx) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    intro ε hε; exact ⟨W, hW, by simpa using hε⟩
  exact fun x hx => hle hx

theorem inValuationClosure_of_fraction_subalgebra {κ κ' : Subfield Ω} (L : IntermediateField κ Ω) (A : Subalgebra κ L)
    (M : IntermediateField κ' Ω) (hfrac : ∀ g : L, ∃ a ∈ A, ∃ h ∈ A, g = a / h)
    (hA : ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ M, w ((g : Ω) - f) < ε) :
    ThickLocalUniformization.InValuationClosure w (L : Set Ω) (M : Set Ω) := by
  intro x hx
  obtain ⟨a, ha, h, hh, e⟩ := hfrac ⟨x, hx⟩
  have hmem : ∀ g ∈ A, ((g : L) : Ω) ∈ valuationClosure w M.toSubfield := fun g hg => hA g hg
  have : x = ((a : L) : Ω) / ((h : L) : Ω) := by
    have := congrArg (fun z : L => (z : Ω)) e; simpa using this
  rw [this]
  exact (valuationClosure w M.toSubfield).div_mem (hmem a ha) (hmem h hh)

theorem isThick_of_ringEquiv_isometry {p : ℕ} {H K : Type u} [Field H] [Field K] {vH : Valuation H ℝ≥0} {vK : Valuation K ℝ≥0}
    (e : H ≃+* K) (he : ∀ y, vK (e y) = vH y) (h : ThickLocalUniformization.IsThick p vH) : ThickLocalUniformization.IsThick p vK := by
  intro m b hb
  have hb' : ThickLocalUniformization.IsPIndependent p (fun i => e.symm (b i)) := by
    intro a ha i
    have h1 : ∑ i, b i * (e (a i)) ^ p = 0 := by
      have := congrArg e ha
      simpa [map_sum, map_mul, map_pow] using this
    have := hb (fun i => e (a i)) h1 i
    simpa using this
  obtain ⟨c, hc, hcb⟩ := h m _ hb'
  refine ⟨c, hc, fun a i => ?_⟩
  have h2 := hcb (fun j => e.symm (a j)) i
  have e1 : ∀ y, vH (e.symm y) = vK y := fun y => by rw [← he, RingEquiv.apply_symm_apply]
  have e2 : (∑ j, e.symm (b j) * e.symm (a j) ^ p) = e.symm (∑ j, b j * a j ^ p) := by
    simp [map_sum, map_mul, map_pow]
  rw [e2, e1, e1] at h2
  exact h2

theorem isPBasis_map_ringEquiv {p : ℕ} {H K : Type u} [Field H] [Field K] (e : H ≃+* K) {n : ℕ} {t : Fin n → H}
    (ht : ThickLocalUniformization.IsPBasis p t) : ThickLocalUniformization.IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    simpa [map_sum, map_mul, map_pow, map_prod] using this
  · have h1 : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb]; simp [map_sum, map_mul, map_pow, map_prod]
    have := hu _ h1
    funext I
    have h2 := congrFun this I
    rw [← h2]; simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
