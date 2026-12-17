import Desingularization.SemistableReduction.OrthonormalFrames.IntegralEvaluationApproximation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateClosure
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def normedAlgebraSubfield (P : Subfield H) : NormedAlgebra P H :=
  { (inferInstance : Algebra P H) with
    norm_smul_le := fun c x => by rw [Algebra.smul_def, norm_mul]; rfl }

noncomputable def boundedDenominators (P : Subfield H) (w : Fin m → H) (Pc : Subfield H)
    (hPc : (Pc : Set H) = closure (adjoinSubfield P w : Set H)) : Subalgebra P H where
  carrier := {z | z ∈ Pc ∧ ∃ c ∈ tateClosure P w, c ≠ 0 ∧ ∀ n : ℕ, c * z ^ n ∈ tateClosure P w}
  mul_mem' := by
    rintro z1 z2 ⟨h1, c1, hc1, hc10, hn1⟩ ⟨h2, c2, hc2, hc20, hn2⟩
    refine ⟨Pc.mul_mem h1 h2, c1 * c2, (tateClosure P w).mul_mem hc1 hc2, mul_ne_zero hc10 hc20, fun n => ?_⟩
    have e : c1 * c2 * (z1 * z2) ^ n = (c1 * z1 ^ n) * (c2 * z2 ^ n) := by ring
    rw [e]; exact (tateClosure P w).mul_mem (hn1 n) (hn2 n)
  add_mem' := by
    rintro z1 z2 ⟨h1, c1, hc1, hc10, hn1⟩ ⟨h2, c2, hc2, hc20, hn2⟩
    refine ⟨Pc.add_mem h1 h2, c1 * c2, (tateClosure P w).mul_mem hc1 hc2, mul_ne_zero hc10 hc20, fun n => ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine (tateClosure P w).sum_mem fun k _ => ?_
    have e : c1 * c2 * (z1 ^ k * z2 ^ (n - k) * (n.choose k : H))
        = (c1 * z1 ^ k) * (c2 * z2 ^ (n - k)) * (n.choose k : H) := by ring
    rw [e]
    exact (tateClosure P w).mul_mem ((tateClosure P w).mul_mem (hn1 k) (hn2 _)) (natCast_mem (tateClosure P w) _)
  algebraMap_mem' := by
    intro c
    refine ⟨subfield_subset_closure_adjoinSubfield hPc c.2, 1, (tateClosure P w).one_mem, one_ne_zero, fun n => ?_⟩
    rw [one_mul]
    exact (tateClosure P w).pow_mem (polynomialValues_le_tateClosure (mem_polynomialValues_of_mem c.2)) n

theorem mem_tateClosure_of_mul_pow_mem (hP3 : UniversalPolydiscs.MemClosurePolynomialsOfLeadingForms.{u}) (hG : IsGaussVariables P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (adjoinSubfield P w : Set H)) {x c : H} (hx : x ∈ Pc)
    (hc : c ∈ tateClosure P w) (hc0 : c ≠ 0) (hcx : ∀ n : ℕ, c * x ^ n ∈ tateClosure P w) : x ∈ tateClosure P w := by
  letI := normedAlgebraSubfield P
  have hR : x ∈ boundedDenominators P w Pc hPc := ⟨hx, c, hc, hc0, hcx⟩
  have hcl : x ∈ closure (IntermediateField.adjoin P (Set.range w) : Set H) := by
    have h1 : (adjoinSubfield P w : Set H) ⊆ (IntermediateField.adjoin P (Set.range w) : Set H) := by
      have : adjoinSubfield P w ≤ (IntermediateField.adjoin P (Set.range w)).toSubfield := by
        refine sup_le (fun p hp => ?_) (Subfield.closure_le.2 (IntermediateField.subset_adjoin _ _))
        exact IntermediateField.algebraMap_mem _ (⟨p, hp⟩ : P)
      exact this
    have : x ∈ closure (adjoinSubfield P w : Set H) := by rw [← hPc]; exact hx
    exact closure_mono h1 this
  have key := hP3 P H m w (boundedDenominators P w Pc hPc)
    (fun a => ⟨hG.1 a, polynomialValues_subset_adjoinSubfield.trans (subset_closure.trans hPc.symm.subset) (apply_mem_polynomialValues a),
      1, (tateClosure P w).one_mem, one_ne_zero, fun n => by
        rw [one_mul]; exact (tateClosure P w).pow_mem (polynomialValues_le_tateClosure (apply_mem_polynomialValues a)) n⟩)
    (fun r hr => by obtain ⟨y, hy, hy'⟩ := hnorm r hr; exact ⟨⟨y, hy⟩, hy'⟩)
    (fun G I => norm_coeff_le_norm_eval₂_of_isGaussVariables hG G I)
    (fun z hz hz0 => by
      obtain ⟨hzP, c', hc', hc'0, hcz'⟩ := hz
      obtain ⟨A, hA⟩ := exists_norm_sub_eval₂_lt_norm_of_mul_pow_mem hG hnorm hPc hzP hz0 hc' hc'0 hcz'
      exact ⟨A, hA⟩)
    x hR hcl
  show x ∈ closure (polynomialValues P w : Set H)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨G, hG'⟩ := key ε hε
  exact ⟨_, ⟨G, rfl⟩, by rw [dist_eq_norm]; exact hG'⟩

end Desingularization.SemistableReduction.AffinoidFrames.TateClosure
