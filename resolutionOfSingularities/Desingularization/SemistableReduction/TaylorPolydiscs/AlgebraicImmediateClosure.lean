import Desingularization.SemistableReduction.TaylorPolydiscs.FieldRangeAdjoin
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs
open Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

theorem algebraicImmediateMemClosure_of_existsDenseOrthonormal {p : ℕ} [Fact p.Prime] (hS : Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsDenseOrthonormalFamilyOfSeparable.{u} p) : AlgebraicImmediateMemClosureOfMaximal.{u} p := by
  intro P E _ _ _ _ _ _ m y hP hy hG halg himm x
  have : IsAlgClosed P := hP.ac
  have : CharP E p := charP_of_injective_algebraMap (algebraMap P E).injective p
  set F0 := IntermediateField.adjoin P (Set.range y) with hF0
  set K' := (algebraMap P E).fieldRange with hK'
  set S : Subfield E := K' ⊔ Subfield.closure (Set.range y) with hSdef
  have hS0 : F0.toSubfield = S := toSubfield_adjoin_range_eq_sup_closure y
  have : CharP S p := ⟨fun k => by
    rw [← CharP.cast_eq_zero_iff E p k]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext (by simpa using h)⟩
  have hxS : IsIntegral S x := by
    have h1 := isAlgebraic_toSubfield_of_isAlgebraic F0 (halg x)
    rw [hS0] at h1
    exact h1.isIntegral
  obtain ⟨n, hsep⟩ := exists_isSeparable_pow_char_pow (K := S) (p := p) x hxS
  set θ := x ^ p ^ n with hθdef
  set Kcs : Subfield E := F0.toSubfield.topologicalClosure with hKcs
  have hθ : θ ∈ Kcs := by
    set F : Subfield E := K' ⊔ Subfield.closure (insert θ (Set.range y)) with hF
    obtain ⟨r, β, hβF, hβ1, horth, hdense⟩ := hS E K' F F.topologicalClosure (sphericallyComplete_fieldRange hP.sph)
      (fun r hr => by obtain ⟨a, ha⟩ := hP.onto r hr; exact ⟨_, ⟨a, rfl⟩, by rw [norm_algebraMap', ha]⟩)
      0 m Fin.elim0 y θ isOrthonormalPBasis_empty (norm_coeff_le_norm_eval_of_coeff_mem_fieldRange y hG) hy hsep rfl rfl
    have hβn : ∀ i, ‖β i‖ = 1 := fun i => le_antisymm (hβ1 i).2 (by
      have := horth (fun i' => if i' = i then 1 else 0) i 0
      simpa using this)
    have hr0 : r ≠ 0 := by
      rintro rfl
      obtain ⟨a, h, -, hlt⟩ := hdense 1 (one_mem _) 1 one_pos
      simp at hlt
    have hr1 : r < 2 := by
      by_contra hr2
      push Not at hr2
      set i0 : Fin r := ⟨0, by omega⟩
      set i1 : Fin r := ⟨1, by omega⟩
      have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      have hb0 : β i0 ≠ 0 := fun h => by
        have := hβn i0; rw [h, norm_zero] at this; exact zero_ne_one this
      have hb1 : β i1 ≠ 0 := fun h => by
        have := hβn i1; rw [h, norm_zero] at this; exact zero_ne_one this
      obtain ⟨c, hc, hlt⟩ := himm (β i1 / β i0) (div_ne_zero hb1 hb0)
      obtain ⟨A, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval y hc
      rw [norm_div (β i1), hβn, hβn, div_one] at hlt
      have e : β i1 / β i0 - aeval y A / aeval y Q =
          (β i1 * aeval y Q - β i0 * aeval y A) / (β i0 * aeval y Q) := by
        rw [div_sub_div _ _ hb0 hQ]
      rw [e, norm_div, norm_mul, hβn, one_mul, div_lt_one (norm_pos_iff.mpr hQ)] at hlt
      obtain ⟨I0, hI0⟩ := exists_norm_aeval_le_norm_coeff y hy Q
      have h2 := horth (fun i' => if i' = i1 then MvPolynomial.map (algebraMap P E).rangeRestrictField Q
        else if i' = i0 then -MvPolynomial.map (algebraMap P E).rangeRestrictField A else 0) i1 I0
      simp only [if_true] at h2
      rw [coeff_map_rangeRestrictField, norm_algebraMap'] at h2
      have hsum : (∑ i', β i' * aeval y (if i' = i1 then MvPolynomial.map (algebraMap P E).rangeRestrictField Q
          else if i' = i0 then -MvPolynomial.map (algebraMap P E).rangeRestrictField A else 0)) = β i1 * aeval y Q - β i0 * aeval y A := by
        rw [Finset.sum_eq_add i1 i0 hne (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
        simp only [if_true, if_neg hne.symm, map_neg, aeval_map_rangeRestrictField]
        ring
      rw [hsum] at h2
      linarith
    obtain rfl : r = 1 := by omega
    have hβ0K : β 0 ∈ Kcs := by
      show β 0 ∈ closure (F0.toSubfield : Set E)
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, h, -, hlt⟩ := hdense (β 0 ^ 2) (pow_mem (hβ1 0).1 2) ε hε
      rw [Fin.sum_univ_one] at hlt
      refine ⟨aeval y (a 0) / aeval y h, div_mem (aeval_mem_adjoin_range y _) (aeval_mem_adjoin_range y _), ?_⟩
      rw [dist_eq_norm]
      have e : β 0 ^ 2 - β 0 * aeval y (a 0) / aeval y h = β 0 * (β 0 - aeval y (a 0) / aeval y h) := by
        ring
      rw [e, norm_mul, hβn, one_mul] at hlt
      exact hlt
    have hθK1 : θ ∈ F.topologicalClosure :=
      Subfield.le_topologicalClosure _ ((le_sup_right : Subfield.closure (insert θ (Set.range y)) ≤ F)
        (Subfield.subset_closure (Set.mem_insert _ _)))
    have hcl : θ ∈ closure (Kcs : Set E) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, h, -, hlt⟩ := hdense θ hθK1 ε hε
      rw [Fin.sum_univ_one] at hlt
      refine ⟨β 0 * aeval y (a 0) / aeval y h, ?_, by rw [dist_eq_norm]; exact hlt⟩
      rw [mul_div_assoc]
      exact mul_mem hβ0K (Subfield.le_topologicalClosure _ (div_mem (aeval_mem_adjoin_range y _) (aeval_mem_adjoin_range y _)))
    rw [(Subfield.isClosed_topologicalClosure _).closure_eq] at hcl
    exact hcl
  have key : ∀ n (z : E), z ^ p ^ n ∈ closure (F0 : Set E) → z ∈ closure (F0 : Set E) := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      apply mem_closure_of_pow_char_mem_closure y hy hG himm z
      apply ih
      rw [← pow_mul, ← pow_succ']
      exact hz
  exact key n x hθ

end Desingularization.SemistableReduction.UniversalPolydiscs
