import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegerEvaluationNorm
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def normalizedPolynomial (P : Subfield H) : NormedAlgebra P H :=
  { (inferInstance : Algebra P H) with
    norm_smul_le := fun c x => by rw [Algebra.smul_def, norm_mul]; rfl }

noncomputable def reducedBase (P : Subfield H) (w : Fin m → H) (Pc : Subfield H)
    (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) : Subalgebra P H where
  carrier := {z | z ∈ Pc ∧ ∃ c ∈ tateAlgebra P w, c ≠ 0 ∧ ∀ n : ℕ, c * z ^ n ∈ tateAlgebra P w}
  mul_mem' := by
    rintro z1 z2 ⟨h1, c1, hc1, hc10, hn1⟩ ⟨h2, c2, hc2, hc20, hn2⟩
    refine ⟨Pc.mul_mem h1 h2, c1 * c2, (tateAlgebra P w).mul_mem hc1 hc2, mul_ne_zero hc10 hc20, fun n => ?_⟩
    have e : c1 * c2 * (z1 * z2) ^ n = (c1 * z1 ^ n) * (c2 * z2 ^ n) := by ring
    rw [e]; exact (tateAlgebra P w).mul_mem (hn1 n) (hn2 n)
  add_mem' := by
    rintro z1 z2 ⟨h1, c1, hc1, hc10, hn1⟩ ⟨h2, c2, hc2, hc20, hn2⟩
    refine ⟨Pc.add_mem h1 h2, c1 * c2, (tateAlgebra P w).mul_mem hc1 hc2, mul_ne_zero hc10 hc20, fun n => ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine (tateAlgebra P w).sum_mem fun k _ => ?_
    have e : c1 * c2 * (z1 ^ k * z2 ^ (n - k) * (n.choose k : H))
        = (c1 * z1 ^ k) * (c2 * z2 ^ (n - k)) * (n.choose k : H) := by ring
    rw [e]
    exact (tateAlgebra P w).mul_mem ((tateAlgebra P w).mul_mem (hn1 k) (hn2 _)) (natCast_mem (tateAlgebra P w) _)
  algebraMap_mem' := by
    intro c
    refine ⟨polynomial_sub_const hPc c.2, 1, (tateAlgebra P w).one_mem, one_ne_zero, fun n => ?_⟩
    rw [one_mul]
    exact (tateAlgebra P w).pow_mem (powerBounded_le_tateAlgebra (C_mem_powerBounded c.2)) n

theorem mem_tateAlgebra_of_bounded (hP3 : HullDynamics.cubicPolynomial.{u}) (hG : GaussLemma P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) {x c : H} (hx : x ∈ Pc)
    (hc : c ∈ tateAlgebra P w) (hc0 : c ≠ 0) (hcx : ∀ n : ℕ, c * x ^ n ∈ tateAlgebra P w) : x ∈ tateAlgebra P w := by
  letI := normalizedPolynomial P
  have hR : x ∈ reducedBase P w Pc hPc := ⟨hx, c, hc, hc0, hcx⟩
  have hcl : x ∈ closure (IntermediateField.adjoin P (Set.range w) : Set H) := by
    have h1 : (Rationality P w : Set H) ⊆ (IntermediateField.adjoin P (Set.range w) : Set H) := by
      have : Rationality P w ≤ (IntermediateField.adjoin P (Set.range w)).toSubfield := by
        refine sup_le (fun p hp => ?_) (Subfield.closure_le.2 (IntermediateField.subset_adjoin _ _))
        exact IntermediateField.algebraMap_mem _ (⟨p, hp⟩ : P)
      exact this
    have : x ∈ closure (Rationality P w : Set H) := by rw [← hPc]; exact hx
    exact closure_mono h1 this
  have key := hP3 P H m w (reducedBase P w Pc hPc)
    (fun a => ⟨hG.1 a, powerBounded_le_rational.trans (subset_closure.trans hPc.symm.subset) (X_mem_powerBounded a),
      1, (tateAlgebra P w).one_mem, one_ne_zero, fun n => by
        rw [one_mul]; exact (tateAlgebra P w).pow_mem (powerBounded_le_tateAlgebra (X_mem_powerBounded a)) n⟩)
    (fun r hr => by obtain ⟨y, hy, hy'⟩ := hnorm r hr; exact ⟨⟨y, hy⟩, hy'⟩)
    (fun G I => gaussNorm_polynomial hG G I)
    (fun z hz hz0 => by
      obtain ⟨hzP, c', hc', hc'0, hcz'⟩ := hz
      obtain ⟨A, hA⟩ := norm_lt_scaled hG hnorm hPc hzP hz0 hc' hc'0 hcz'
      exact ⟨A, hA⟩)
    x hR hcl
  show x ∈ closure (powerSeries P w : Set H)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨G, hG'⟩ := key ε hε
  exact ⟨_, ⟨G, rfl⟩, by rw [dist_eq_norm]; exact hG'⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
