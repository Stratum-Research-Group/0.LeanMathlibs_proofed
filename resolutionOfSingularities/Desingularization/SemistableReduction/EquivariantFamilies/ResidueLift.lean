import Desingularization.SemistableReduction.EquivariantFamilies.TransformedEmbedding
open Set IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

variable (K) in
noncomputable def residueFieldOfAdjoin (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : IntermediateField k κ where
  carrier := {c | ∃ x ∈ adjoinTuple K a, ‖x‖ ≤ 1 ∧ x.coeff 0 = c}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x * y, mul_mem hx hy, by rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hy1,
      Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hx1 hy1⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, add_mem hx hy, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 hy1),
      Desingularization.AbsorbingWords.RealHahnSeries.coeff_add _ _ _⟩
  algebraMap_mem' c := ⟨algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c, IntermediateField.algebraMap_mem _ c, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _, by rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    by_cases h0 : x.coeff 0 = 0
    · exact ⟨0, zero_mem _, by simp, by rw [h0, inv_zero]; rfl⟩
    · have hx1' : ‖x‖ = 1 := le_antisymm hx1 (not_lt.1 fun h => h0 ((Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one hx1).2 h))
      have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx1', inv_one]
      refine ⟨x⁻¹, inv_mem hx, hxi, ?_⟩
      have e := Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hx1 hxi
      rw [mul_inv_cancel₀ (fun h => by rw [h, norm_zero] at hx1'; exact zero_ne_one hx1'),
        Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_one] at e
      exact eq_inv_of_mul_eq_one_right e.symm

theorem residueIntermediateField_le_residueFieldOfAdjoin (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField K.val ≤ residueFieldOfAdjoin K a := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, (le_sup_left : K ≤ adjoinTuple K a) f.2, hf, rfl⟩

theorem coeff_zero_mem_residueFieldOfAdjoin {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (ha : ∀ i, ‖a i‖ ≤ 1) (i : Fin N) : (a i).coeff 0 ∈ residueFieldOfAdjoin K a :=
  ⟨a i, (le_sup_right : adjoin k (range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩), ha i, rfl⟩

variable (K) in
noncomputable def liftResidue (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (c : κ) : Desingularization.AbsorbingWords.RealHahnSeries κ := by
  classical
  exact if hc : c ∈ residueFieldOfAdjoin K a ∧ c ≠ 0 ∧ c ≠ 1 then Classical.choose hc.1 else if c = 1 then 1 else 0

theorem liftResidue_zero (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : liftResidue K a 0 = 0 := by simp [liftResidue]

theorem liftResidue_one (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : liftResidue K a 1 = 1 := by simp [liftResidue]

theorem liftResidue_mem_norm_le_coeff_zero {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {c : κ} (hc : c ∈ residueFieldOfAdjoin K a) :
    liftResidue K a c ∈ adjoinTuple K a ∧ ‖liftResidue K a c‖ ≤ 1 ∧ (liftResidue K a c).coeff 0 = c := by
  classical
  by_cases h0 : c = 0
  · subst h0; rw [liftResidue_zero]; exact ⟨zero_mem _, by simp, rfl⟩
  by_cases h1 : c = 1
  · subst h1; rw [liftResidue_one]; exact ⟨one_mem _, by simp, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_one⟩
  have hc' : c ∈ residueFieldOfAdjoin K a ∧ c ≠ 0 ∧ c ≠ 1 := ⟨hc, h0, h1⟩
  have e : liftResidue K a c = Classical.choose hc'.1 := by simp only [liftResidue, dif_pos hc']
  rw [e]
  exact Classical.choose_spec hc'.1

variable (K) in
noncomputable def liftCoeffs (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (q : κ[X]) : (Desingularization.AbsorbingWords.RealHahnSeries κ)[X] :=
  ∑ i ∈ q.support, C (liftResidue K a (q.coeff i)) * X ^ i

theorem coeff_liftCoeffs (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (q : κ[X]) (n : ℕ) :
    (liftCoeffs K a q).coeff n = liftResidue K a (q.coeff n) := by
  classical
  simp only [liftCoeffs, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, liftResidue_zero]

theorem exists_residue_additivePolyEval (p : ℕ) {c : (Desingularization.AbsorbingWords.RealHahnSeries κ)[X]} {c' : κ[X]} (hc : ∀ i, ‖c.coeff i‖ ≤ 1)
    (hc' : ∀ i, (c.coeff i).coeff 0 = c'.coeff i) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ‖x‖ ≤ 1) :
    ∃ y : Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ, (y : Desingularization.AbsorbingWords.RealHahnSeries κ) = Desingularization.AbsorbingWords.additivePolyEval p c x ∧ Desingularization.AbsorbingWords.GaussPointIsometries.residue y = Desingularization.AbsorbingWords.additivePolyEval p c' (x.coeff 0) := by
  set d := max c.natDegree c'.natDegree + 1
  refine ⟨∑ i ∈ Finset.range d, (⟨c.coeff i, hc i⟩ : Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ) * ⟨x, hx⟩ ^ p ^ i, ?_, ?_⟩
  · rw [Desingularization.AbsorbingWords.additivePolyEval, sum_over_range' c (f := fun i a => a * x ^ p ^ i) (fun n => zero_mul _) d (by omega)]
    change (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).subtype _ = _
    simp [map_sum]
  · rw [Desingularization.AbsorbingWords.additivePolyEval, sum_over_range' c' (f := fun i a => a * x.coeff 0 ^ p ^ i) (fun n => zero_mul _) d
      (by omega), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    change (c.coeff i).coeff 0 * x.coeff 0 ^ p ^ i = _
    rw [hc']

theorem norm_characterEval_le_one_and_coeff_zero (p : ℕ) {ι : Type*} [Fintype ι] (χ : ι → (Desingularization.AbsorbingWords.RealHahnSeries κ)[X]) (χ' : ι → κ[X])
    (hc : ∀ j i, ‖(χ j).coeff i‖ ≤ 1) (hc' : ∀ j i, ((χ j).coeff i).coeff 0 = (χ' j).coeff i)
    (z : ι → Desingularization.AbsorbingWords.RealHahnSeries κ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖Desingularization.AbsorbingWords.characterEval p χ z‖ ≤ 1 ∧ (Desingularization.AbsorbingWords.characterEval p χ z).coeff 0 = Desingularization.AbsorbingWords.characterEval p χ' (fun j => (z j).coeff 0) := by
  choose y hy1 hy2 using fun j => exists_residue_additivePolyEval (κ := κ) p (hc j) (hc' j) (hz j)
  have e : Desingularization.AbsorbingWords.characterEval p χ z = ((∑ j, y j : Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ) : Desingularization.AbsorbingWords.RealHahnSeries κ) := by
    rw [Desingularization.AbsorbingWords.characterEval]
    change _ = (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).subtype _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (hy1 j).symm
  refine ⟨by rw [e]; exact (∑ j, y j).2, ?_⟩
  rw [e]
  change Desingularization.AbsorbingWords.GaussPointIsometries.residue _ = _
  rw [map_sum, Desingularization.AbsorbingWords.characterEval]
  exact Finset.sum_congr rfl fun j _ => hy2 j

theorem norm_det_eq_one {e : ℕ} (M : Matrix (Fin e) (Fin e) (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (h : (Matrix.of fun i j => (M i j).coeff 0).det ≠ 0) : ‖M.det‖ = 1 := by
  set MO : Matrix (Fin e) (Fin e) (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ) := fun i j => ⟨M i j, hM i j⟩
  have e1 : M.det = (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).subtype MO.det := by
    rw [RingHom.map_det]; rfl
  have e2 : Desingularization.AbsorbingWords.GaussPointIsometries.residue MO.det = (Matrix.of fun i j => (M i j).coeff 0).det := by
    rw [RingHom.map_det]; rfl
  have h1 : ‖M.det‖ ≤ 1 := by rw [e1]; exact MO.det.2
  refine le_antisymm h1 (not_lt.1 fun hlt => h ?_)
  rw [← e2]
  have hlt' := hlt
  rw [e1] at hlt'
  exact (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one (by exact MO.det.2)).2 hlt'

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
