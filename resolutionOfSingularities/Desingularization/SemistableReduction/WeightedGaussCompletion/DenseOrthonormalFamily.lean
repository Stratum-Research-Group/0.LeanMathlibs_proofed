import Desingularization.WeightedSupNorm.TopologicalClosureAdjoin
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UnramifiedResidueBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

def IsOrthonormalBasis (Kc K1 : Subfield Kb) {r : ℕ} (β : Fin r → Kb) : Prop :=
  (∀ i, β i ∈ K1 ∧ ‖β i‖ ≤ 1) ∧
  (∀ c : Fin r → Kb, (∀ i, c i ∈ Kc) → ∀ j, ‖c j‖ ≤ ‖∑ i, β i * c i‖) ∧
  ∀ x ∈ K1, ∃ c : Fin r → Kb, (∀ i, c i ∈ Kc) ∧ x = ∑ i, β i * c i

theorem norm_le_norm_sum_mul_of_mem_adjoin {e r : ℕ} (K'' K1 : Subfield Kb) (s : Fin e → Kb) (β : Fin r → Kb)
    (hs : ∀ i, ‖s i‖ ≤ 1) (hBD : Desingularization.SemistableReduction.AlgClosedValuedFields.IsDenseOrthonormalFamily K'' K1 s β) (c : Fin r → Kb)
    (hc : ∀ i, c i ∈ (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb)) (j : Fin r) :
    ‖c j‖ ≤ ‖∑ i, β i * c i‖ := by
  obtain ⟨Q, A, hQ, hA⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_common_denominator K'' s c hc
  set q := MvPolynomial.aeval s Q
  have hq : 0 < ‖q‖ := norm_pos_iff.2 hQ
  have hsum : (∑ i, β i * c i) * q = ∑ i, β i * MvPolynomial.aeval s (A i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hA i]
  have hT : ‖MvPolynomial.aeval s (A j)‖ ≤ ‖∑ i, β i * MvPolynomial.aeval s (A i)‖ :=
    Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_aeval_le K'' s hs (A j) (norm_nonneg _) fun I => hBD.2.1 A j I
  rw [← hsum, ← hA j, norm_mul, norm_mul] at hT
  exact le_of_mul_le_mul_right hT hq

theorem norm_le_norm_sum_mul_of_mem_topologicalClosure {e r : ℕ} (K'' Kc K1 : Subfield Kb) (s : Fin e → Kb) (β : Fin r → Kb)
    (hs : ∀ i, ‖s i‖ ≤ 1)
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hBD : Desingularization.SemistableReduction.AlgClosedValuedFields.IsDenseOrthonormalFamily K'' K1 s β) (c : Fin r → Kb) (hc : ∀ i, c i ∈ Kc) (j : Fin r) :
    ‖c j‖ ≤ ‖∑ i, β i * c i‖ := by
  have key : ∀ η : ℝ, 0 < η → ‖c j‖ ≤ max ‖∑ i, β i * c i‖ η := by
    intro η hη
    have hd : ∀ i, ∃ y ∈ (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb), ‖c i - y‖ < η := by
      intro i
      have hx := hc i
      rw [← SetLike.mem_coe, hKc, Metric.mem_closure_iff] at hx
      obtain ⟨y, hy, hxy⟩ := hx η hη
      exact ⟨y, hy, by rwa [dist_eq_norm] at hxy⟩
    choose c' hc'L hc'η using hd
    have h1 : ‖c j‖ ≤ max ‖c' j‖ η := by
      have e : c j = c' j + (c j - c' j) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl (hc'η j).le)
    have h2 : ‖c' j‖ ≤ ‖∑ i, β i * c' i‖ := norm_le_norm_sum_mul_of_mem_adjoin K'' K1 s β hs hBD c' hc'L j
    have h3 : ‖∑ i, β i * (c' i - c i)‖ ≤ η := by
      refine Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_sum_le_of_forall_le _ _ hη.le fun i _ => ?_
      rw [norm_mul, ← norm_neg (c' i - c i), neg_sub]
      calc ‖β i‖ * ‖c i - c' i‖ ≤ 1 * η := by
            gcongr
            · exact (hBD.1 i).2
            · exact (hc'η i).le
        _ = η := one_mul η
    have h4 : ∑ i, β i * c' i = ∑ i, β i * c i + ∑ i, β i * (c' i - c i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h5 : ‖∑ i, β i * c' i‖ ≤ max ‖∑ i, β i * c i‖ η := by
      rw [h4]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl h3)
    exact h1.trans (max_le (h2.trans h5) (le_max_right _ _))
  by_contra hlt
  push Not at hlt
  set T := ‖∑ i, β i * c i‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have := key ((‖c j‖ + T) / 2) (by linarith)
  rw [max_eq_right (by linarith)] at this
  linarith

theorem exists_eq_sum_mul_of_mem [CompleteSpace Kb] {e r : ℕ} (K'' Kc K1 : Subfield Kb) (s : Fin e → Kb)
    (β : Fin r → Kb) (hc : IsClosed (Kc : Set Kb)) (hnt : ∃ x ∈ Kc, 1 < ‖x‖)
    (hLKc : (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) ≤ Kc)
    (hBD : Desingularization.SemistableReduction.AlgClosedValuedFields.IsDenseOrthonormalFamily K'' K1 s β) (x : Kb) (hx : x ∈ K1) :
    ∃ c : Fin r → Kb, (∀ i, c i ∈ Kc) ∧ x = ∑ i, β i * c i := by
  set W := Submodule.span Kc (Set.range β)
  haveI : FiniteDimensional Kc W := FiniteDimensional.span_of_finite Kc (Set.finite_range β)
  have hW : IsClosed (W : Set Kb) := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isClosed_of_finiteDimensional Kc hc hnt W
  have hxW : x ∈ W := by
    rw [← SetLike.mem_coe, ← hW.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, h, hh, hxa⟩ := hBD.2.2 x hx ε hε
    refine ⟨∑ i, β i * MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h, ?_, ?_⟩
    · refine W.sum_mem fun i _ => ?_
      have ht : MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h ∈ Kc :=
        hLKc (Subfield.div_mem _ (Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.aeval_mem_sup_closure_range K'' s (a i)) (Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.aeval_mem_sup_closure_range K'' s h))
      have := W.smul_mem (⟨_, ht⟩ : Kc) (Submodule.subset_span ⟨i, rfl⟩)
      convert this using 1
      show _ = (MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h) * β i
      ring
    · rwa [dist_eq_norm]
  obtain ⟨c, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 hxW
  refine ⟨fun i => (c i : Kb), fun i => (c i).2, ?_⟩
  rw [← hcx]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (c i : Kb) * β i = _
  ring

theorem isOrthonormalBasis_of_isDenseOrthonormalFamily [CompleteSpace Kb] {e r : ℕ} (K'' Kc K1 : Subfield Kb) (s : Fin e → Kb)
    (β : Fin r → Kb) (hs : ∀ i, ‖s i‖ ≤ 1) (hc : IsClosed (Kc : Set Kb)) (hnt : ∃ x ∈ Kc, 1 < ‖x‖)
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hBD : Desingularization.SemistableReduction.AlgClosedValuedFields.IsDenseOrthonormalFamily K'' K1 s β) : IsOrthonormalBasis Kc K1 β := by
  have hLKc : (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) ≤ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure hx
  exact ⟨fun i => hBD.1 i, fun c hc' j => norm_le_norm_sum_mul_of_mem_topologicalClosure K'' Kc K1 s β hs hKc hBD c hc' j,
    fun x hx => exists_eq_sum_mul_of_mem K'' Kc K1 s β hc hnt hLKc hBD x hx⟩

end Desingularization.SemistableReduction.AdditivePolynomials.UnramifiedResidueBasis
