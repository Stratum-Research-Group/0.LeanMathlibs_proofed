import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.EquivariantFamilies.RangeClosure
import Desingularization.SemistableReduction.EquivariantFamilies.EquivariantSpecialization
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {n : ℕ}

noncomputable def constantParameters (α₀ : Fin n → κ) (t₀ : κ) : Fin (n + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) (Desingularization.AbsorbingWords.RealHahnSeries.C t₀)

theorem constantParameters_castSucc (α₀ : Fin n → κ) (t₀ : κ) (i : Fin n) :
    constantParameters α₀ t₀ (Fin.castSucc i) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := Fin.snoc_castSucc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ _

theorem constantParameters_last (α₀ : Fin n → κ) (t₀ : κ) : constantParameters α₀ t₀ (Fin.last n) = Desingularization.AbsorbingWords.RealHahnSeries.C t₀ :=
  Fin.snoc_last (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _

theorem norm_constantParameters_le_one (α₀ : Fin n → κ) (t₀ : κ) (i : Fin (n + 1)) : ‖constantParameters α₀ t₀ i‖ ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [constantParameters_last]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _
  · rw [constantParameters_castSucc]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _

variable (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin n → κ) (t₀ : κ)

variable {P₀ α₀ t₀}

theorem coeff_zero_evalAtPoint_rename (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K}
    (hp : ∀ m, v (p.coeff m) ≤ 1) :
    (evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc p)).coeff 0 =
      ∑ m ∈ p.support, (P₀ (p.coeff m)).coeff 0 * ∏ i, α₀ i ^ m i := by
  rw [evalAtPoint_apply, eval₂_rename]
  have e : (constantParameters α₀ t₀ ∘ Fin.castSucc) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := funext (constantParameters_castSucc α₀ t₀)
  rw [e, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (fun m => (hP _).trans_le (hp m))]
  simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem norm_evalAtPoint_rename_le_one (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K}
    (hp : ∀ m, v (p.coeff m) ≤ 1) : ‖evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc p)‖ ≤ 1 := by
  rw [evalAtPoint_apply, eval₂_rename]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le (fun i => norm_constantParameters_le_one α₀ t₀ _) zero_le_one fun m => (hP _).trans_le (hp m)

theorem exists_mvPolynomial_lift (r : MvPolynomial (Fin n) (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)) :
    ∃ p : MvPolynomial (Fin n) K, (∀ m, ‖P₀ (p.coeff m)‖ ≤ 1) ∧
      ∀ m, (P₀ (p.coeff m)).coeff 0 = r.coeff m := by
  classical
  have hch : ∀ c : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀, ∃ f, ‖P₀ f‖ ≤ 1 ∧ (c : κ) = (P₀ f).coeff 0 := fun c => Desingularization.AbsorbingWords.GaussPointIsometries.mem_residueIntermediateField_iff.1 c.2
  choose F hF1 hF2 using hch
  let F' : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ → K := fun c => if c = 0 then 0 else F c
  have hF'0 : F' 0 = 0 := by simp [F']
  let p : MvPolynomial (Fin n) K := ∑ m ∈ r.support, monomial m (F' (r.coeff m))
  have hp : ∀ m, p.coeff m = F' (r.coeff m) := fun m => by
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, hF'0]
  refine ⟨p, fun m => ?_, fun m => ?_⟩
  · rw [hp]
    by_cases h : r.coeff m = 0
    · simp [F', h]
    · simp only [F', if_neg h]; exact hF1 _
  · rw [hp]
    by_cases h : r.coeff m = 0
    · simp [F', h]
    · simp only [F', if_neg h]; exact (hF2 _).symm

theorem coeff_zero_evalAtPoint_rename_eq_aeval (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K} {r : MvPolynomial (Fin n) (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)}
    (hp1 : ∀ m, ‖P₀ (p.coeff m)‖ ≤ 1) (hp2 : ∀ m, (P₀ (p.coeff m)).coeff 0 = r.coeff m) :
    (evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc p)).coeff 0 = aeval α₀ r := by
  classical
  rw [coeff_zero_evalAtPoint_rename hP (fun m => (hP _).symm.trans_le (hp1 m)), aeval_eq_eval₂Hom, coe_eval₂Hom,
    eval₂_eq']
  have h1 : ∑ m ∈ p.support, (P₀ (coeff m p)).coeff 0 * ∏ i, α₀ i ^ m i =
      ∑ m ∈ p.support ∪ r.support, (P₀ (coeff m p)).coeff 0 * ∏ i, α₀ i ^ m i :=
    Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
      rw [notMem_support_iff.1 hm, map_zero, Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero, zero_mul])
  have h2 : ∑ m ∈ r.support, (algebraMap (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) κ) (coeff m r) * ∏ i, α₀ i ^ m i =
      ∑ m ∈ p.support ∪ r.support, (algebraMap (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) κ) (coeff m r) * ∏ i, α₀ i ^ m i :=
    Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
      rw [notMem_support_iff.1 hm, map_zero, zero_mul])
  rw [h1, h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hp2]; rfl

theorem exists_eq_div_coeff_zero_evalAtPoint (hP : ∀ f, ‖P₀ f‖ = v f) {z : κ}
    (hz : z ∈ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ ⊔ IntermediateField.adjoin k (range α₀) : IntermediateField k κ))
    (hz0 : z ≠ 0) : ∃ p q : MvPolynomial (Fin n) K,
      ‖evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc p)‖ ≤ 1 ∧
      ‖evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc q)‖ ≤ 1 ∧
      (evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc p)).coeff 0 ≠ 0 ∧
      z * (evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc q)).coeff 0 =
        (evalAtPoint P₀ (constantParameters α₀ t₀) (rename Fin.castSucc p)).coeff 0 := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_range_iff] at hz
  obtain ⟨r, s, hrs⟩ := hz
  obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_lift (P₀ := P₀) r
  obtain ⟨q, hq1, hq2⟩ := exists_mvPolynomial_lift (P₀ := P₀) s
  have hs0 : aeval α₀ s ≠ 0 := by intro h0; rw [h0, div_zero] at hrs; exact hz0 hrs
  refine ⟨p, q, norm_evalAtPoint_rename_le_one hP fun m => (hP _).symm.trans_le (hp1 m),
    norm_evalAtPoint_rename_le_one hP fun m => (hP _).symm.trans_le (hq1 m), ?_, ?_⟩
  · rw [coeff_zero_evalAtPoint_rename_eq_aeval hP hp1 hp2]
    intro h0; rw [h0, zero_div] at hrs; exact hz0 hrs
  · rw [coeff_zero_evalAtPoint_rename_eq_aeval hP hp1 hp2, coeff_zero_evalAtPoint_rename_eq_aeval hP hq1 hq2, hrs, div_mul_cancel₀ _ hs0]

noncomputable abbrev residueBoundField (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin n → κ) : IntermediateField k κ :=
  Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ ⊔ IntermediateField.adjoin k (range α₀)

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
