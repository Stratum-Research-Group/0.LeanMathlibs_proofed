import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MovesAndPointClasses
open Set IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hT : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}

variable (K) in
noncomputable def residueIntermediateField (a : Fin N → RealHahnSeriesField κ) : IntermediateField k₀ κ where
  carrier := {c | ∃ x ∈ adjoinParams K a, ‖x‖ ≤ 1 ∧ x.coeff 0 = c}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x * y, mul_mem hx hy, by rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hy1,
      coeff_zero_mul hx1 hy1⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, add_mem hx hy, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 hy1),
      RealHahnSeriesField.coeff_add _ _ _⟩
  algebraMap_mem' c := ⟨algebraMap k (RealHahnSeriesField κ) (algebraMap k₀ k c), IntermediateField.algebraMap_mem _ _, by
    rw [hT.const]; exact RealHahnSeriesField.norm_C_le_one _, by rw [hT.const, RealHahnSeriesField.coeff_C_zero]⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    by_cases h0 : x.coeff 0 = 0
    · exact ⟨0, zero_mem _, by simp, by rw [h0, inv_zero]; rfl⟩
    · have hx1' : ‖x‖ = 1 := le_antisymm hx1 (not_lt.1 fun h => h0 ((coeff_zero_eq_zero_iff hx1).2 h))
      have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx1', inv_one]
      refine ⟨x⁻¹, inv_mem hx, hxi, ?_⟩
      have e := coeff_zero_mul hx1 hxi
      rw [mul_inv_cancel₀ (fun h => by rw [h, norm_zero] at hx1'; exact zero_ne_one hx1'),
        coeff_zero_one] at e
      exact eq_inv_of_mul_eq_one_right e.symm

theorem residueIntermediateField_val_le (a : Fin N → RealHahnSeriesField κ) : hT.residueIntermediateField K.val ≤ residueIntermediateField K a := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, (le_sup_left : K ≤ adjoinParams K a) f.2, hf, rfl⟩

theorem coeff_zero_mem_residueIntermediateField {a : Fin N → RealHahnSeriesField κ} (ha : ∀ i, ‖a i‖ ≤ 1) (i : Fin N) : (a i).coeff 0 ∈ residueIntermediateField K a :=
  ⟨a i, (le_sup_right : adjoin k (range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩), ha i, rfl⟩

variable (K) in
noncomputable def liftResidue (a : Fin N → RealHahnSeriesField κ) (c : κ) : RealHahnSeriesField κ := by
  classical
  exact if hc : c ∈ residueIntermediateField K a ∧ c ≠ 0 ∧ c ≠ 1 then Classical.choose hc.1 else if c = 1 then 1 else 0

theorem liftResidue_zero (a : Fin N → RealHahnSeriesField κ) : liftResidue K a 0 = 0 := by simp [liftResidue]

theorem liftResidue_one (a : Fin N → RealHahnSeriesField κ) : liftResidue K a 1 = 1 := by simp [liftResidue]

theorem liftResidue_mem_and_coeff_zero_eq {a : Fin N → RealHahnSeriesField κ} {c : κ} (hc : c ∈ residueIntermediateField K a) :
    liftResidue K a c ∈ adjoinParams K a ∧ ‖liftResidue K a c‖ ≤ 1 ∧ (liftResidue K a c).coeff 0 = c := by
  classical
  by_cases h0 : c = 0
  · subst h0; rw [liftResidue_zero]; exact ⟨zero_mem _, by simp, rfl⟩
  by_cases h1 : c = 1
  · subst h1; rw [liftResidue_one]; exact ⟨one_mem _, by simp, coeff_zero_one⟩
  have hc' : c ∈ residueIntermediateField K a ∧ c ≠ 0 ∧ c ≠ 1 := ⟨hc, h0, h1⟩
  have e : liftResidue K a c = Classical.choose hc'.1 := by simp only [liftResidue, dif_pos hc']
  rw [e]
  exact Classical.choose_spec hc'.1

variable (K) in
noncomputable def liftPolynomial (a : Fin N → RealHahnSeriesField κ) (q : κ[X]) : (RealHahnSeriesField κ)[X] :=
  ∑ i ∈ q.support, C (liftResidue K a (q.coeff i)) * X ^ i

theorem coeff_liftPolynomial (a : Fin N → RealHahnSeriesField κ) (q : κ[X]) (n : ℕ) :
    (liftPolynomial K a q).coeff n = liftResidue K a (q.coeff n) := by
  classical
  simp only [liftPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, liftResidue_zero]

theorem exists_evalAdditive_mem_integerSubring (p : ℕ) {c : (RealHahnSeriesField κ)[X]} {c' : κ[X]} (hc : ∀ i, ‖c.coeff i‖ ≤ 1)
    (hc' : ∀ i, (c.coeff i).coeff 0 = c'.coeff i) {x : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) :
    ∃ y : integerSubring κ, (y : RealHahnSeriesField κ) = evalAdditive p c x ∧ residueMap y = evalAdditive p c' (x.coeff 0) := by
  set d := max c.natDegree c'.natDegree + 1
  refine ⟨∑ i ∈ Finset.range d, (⟨c.coeff i, hc i⟩ : integerSubring κ) * ⟨x, hx⟩ ^ p ^ i, ?_, ?_⟩
  · rw [evalAdditive, sum_over_range' c (f := fun i a => a * x ^ p ^ i) (fun n => zero_mul _) d (by omega)]
    change (integerSubring κ).subtype _ = _
    simp [map_sum]
  · rw [evalAdditive, sum_over_range' c' (f := fun i a => a * x.coeff 0 ^ p ^ i) (fun n => zero_mul _) d
      (by omega), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    change (c.coeff i).coeff 0 * x.coeff 0 ^ p ^ i = _
    rw [hc']

theorem norm_evalCharacter_le_one_and_coeff_zero (p : ℕ) {ι : Type*} [Fintype ι] (χ : ι → (RealHahnSeriesField κ)[X]) (χ' : ι → κ[X])
    (hc : ∀ j i, ‖(χ j).coeff i‖ ≤ 1) (hc' : ∀ j i, ((χ j).coeff i).coeff 0 = (χ' j).coeff i)
    (z : ι → RealHahnSeriesField κ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖evalCharacter p χ z‖ ≤ 1 ∧ (evalCharacter p χ z).coeff 0 = evalCharacter p χ' (fun j => (z j).coeff 0) := by
  choose y hy1 hy2 using fun j => exists_evalAdditive_mem_integerSubring (κ := κ) p (hc j) (hc' j) (hz j)
  have e : evalCharacter p χ z = ((∑ j, y j : integerSubring κ) : RealHahnSeriesField κ) := by
    rw [evalCharacter]
    change _ = (integerSubring κ).subtype _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (hy1 j).symm
  refine ⟨by rw [e]; exact (∑ j, y j).2, ?_⟩
  rw [e]
  change residueMap _ = _
  rw [map_sum, evalCharacter]
  exact Finset.sum_congr rfl fun j _ => hy2 j

theorem norm_det_eq_one_of_det_coeff_zero_ne_zero {e : ℕ} (M : Matrix (Fin e) (Fin e) (RealHahnSeriesField κ)) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (h : (Matrix.of fun i j => (M i j).coeff 0).det ≠ 0) : ‖M.det‖ = 1 := by
  set MO : Matrix (Fin e) (Fin e) (integerSubring κ) := fun i j => ⟨M i j, hM i j⟩
  have e1 : M.det = (integerSubring κ).subtype MO.det := by
    rw [RingHom.map_det]; rfl
  have e2 : residueMap MO.det = (Matrix.of fun i j => (M i j).coeff 0).det := by
    rw [RingHom.map_det]; rfl
  have h1 : ‖M.det‖ ≤ 1 := by rw [e1]; exact MO.det.2
  refine le_antisymm h1 (not_lt.1 fun hlt => h ?_)
  rw [← e2]
  have hlt' := hlt
  rw [e1] at hlt'
  exact (coeff_zero_eq_zero_iff (by exact MO.det.2)).2 hlt'

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
