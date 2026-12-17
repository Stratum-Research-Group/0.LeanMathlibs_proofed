import Desingularization.LogResolution.PurelyInseparableApproximation.BoundedDenominators
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def tateFractionField (P : Subfield H) (w : Fin m → H) : Subfield H := Subfield.closure (tateAlgebra P w : Set H)

lemma mem_tateFractionField_of_mem_tateAlgebra {x : H} (hx : x ∈ tateAlgebra P w) : x ∈ tateFractionField P w := Subfield.subset_closure hx

lemma mem_tateFractionField_of_mem_adjoinVariables {x : H} (hx : x ∈ adjoinVariables P w) : x ∈ tateFractionField P w := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_div_eq_of_mem_adjoinVariables hx
  exact (tateFractionField P w).div_mem (mem_tateFractionField_of_mem_tateAlgebra (polynomialValues_le_tateAlgebra ha)) (mem_tateFractionField_of_mem_tateAlgebra (polynomialValues_le_tateAlgebra hb))

lemma tateFractionField_le_closure_adjoinVariables {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) :
    tateFractionField P w ≤ Pc := Subfield.closure_le.2 (tateAlgebra_subset_closure_adjoinVariables hPc)

lemma exists_div_ne_zero_eq_of_mem_adjoinVariables {r : H} (hr : r ∈ adjoinVariables P w) :
    ∃ a ∈ polynomialValues P w, ∃ d ∈ polynomialValues P w, d ≠ 0 ∧ a / d = r := by
  obtain ⟨a, ha, d, hd, rfl⟩ := exists_div_eq_of_mem_adjoinVariables hr
  by_cases hd0 : d = 0
  · exact ⟨0, (polynomialValues P w).zero_mem, 1, (polynomialValues P w).one_mem, one_ne_zero, by rw [hd0]; simp⟩
  · exact ⟨a, ha, d, hd, hd0, rfl⟩

lemma mem_subring_of_mem_tateAlgebra (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w) {A : Subring H}
    (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A) {x : H} (hx : x ∈ tateAlgebra P w) : x ∈ A :=
  hTA x _ (memTateAlgebra_norm_of_mem_tateAlgebra hP hG hx)

theorem exists_approx_relation_in_tateFractionField {s : ℕ} {κ : Type} [Fintype κ] (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    (t : κ → H) (ht : ∀ k, t k ∈ A ∧ ‖t k‖ ≤ 1) (γ : Fin s ⊕ κ → H) (hγP : ∀ j, γ j ∈ Pc)
    (hγ : ∑ j, γ j * Sum.elim b t j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin s ⊕ κ → H, (∀ j, r j ∈ tateFractionField P w ∧ r j ∈ Pc) ∧ ∑ j, r j * Sum.elim b t j = 0 ∧
      ∀ j, ‖r j - γ j‖ < ε := by
  classical
  set z := Sum.elim b t with hz
  have hzA : ∀ j, z j ∈ A ∧ ‖z j‖ ≤ 1 := by
    rintro (l | k)
    · exact hb l
    · exact ht k
  have hδ : 0 < ε / 2 := half_pos hε
  have hq : ∀ j, ∃ q ∈ adjoinVariables P w, ‖γ j - q‖ < ε / 2 := by
    intro j
    have : γ j ∈ closure (adjoinVariables P w : Set H) := by rw [← hPc]; exact hγP j
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 this _ hδ
    exact ⟨q, hq, by rwa [← dist_eq_norm]⟩
  choose q hqR hqγ using hq
  choose a ha d hd hd0 had using fun j => exists_div_ne_zero_eq_of_mem_adjoinVariables (hqR j)
  set D := ∏ j, d j with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hd0 j
  have hDT : D ∈ tateAlgebra P w := (tateAlgebra P w).prod_mem fun j _ => polynomialValues_le_tateAlgebra (hd j)
  have hDq : ∀ j, D * q j ∈ tateAlgebra P w := by
    intro j
    have e : D * q j = a j * ∏ k ∈ Finset.univ.erase j, d k := by
      rw [hD, ← had j, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)]
      field_simp [hd0 j]
    rw [e]
    exact (tateAlgebra P w).mul_mem (polynomialValues_le_tateAlgebra (ha j)) ((tateAlgebra P w).prod_mem fun k _ => polynomialValues_le_tateAlgebra (hd k))
  set u := ∑ j, q j * z j with hu
  have hDu : D * u ∈ A := by
    rw [hu, Finset.mul_sum]
    refine A.sum_mem fun j _ => ?_
    rw [← mul_assoc]
    exact A.mul_mem (mem_subring_of_mem_tateAlgebra hP hG hTA (hDq j)) (hzA j).1
  have hu_le : ‖u‖ ≤ ε / 2 := by
    have e : u = ∑ j, (q j - γ j) * z j := by
      rw [hu]; simp only [sub_mul, Finset.sum_sub_distrib, hγ, sub_zero]
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun j _ => ?_
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hzA j).2).trans (hqγ j).le
  obtain ⟨S, hS, hSe⟩ := hctl _ hDu
  have hST : ∀ l, S l ∈ tateAlgebra P w := fun l => mem_tateAlgebra_of_memTateAlgebra hG.1 (hS l)
  have hSle : ∀ l, ‖S l / D‖ ≤ ε / 2 := by
    intro l
    rw [norm_div]
    have h1 := norm_le_of_memTateAlgebra hG.1 (hS l)
    rw [norm_mul] at h1
    have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD0
    rw [div_le_iff₀ hDn]
    calc ‖S l‖ ≤ ‖D‖ * ‖u‖ := h1
      _ ≤ ε / 2 * ‖D‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu_le hDn.le
  set corr : Fin s ⊕ κ → H := Sum.elim (fun l => S l / D) (fun _ => 0) with hcorr
  refine ⟨fun j => q j - corr j, fun j => ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · refine (tateFractionField P w).sub_mem (mem_tateFractionField_of_mem_adjoinVariables (hqR j)) ?_
    rcases j with l | k
    · exact (tateFractionField P w).div_mem (mem_tateFractionField_of_mem_tateAlgebra (hST l)) (mem_tateFractionField_of_mem_tateAlgebra hDT)
    · exact (tateFractionField P w).zero_mem
  · refine Pc.sub_mem (tateFractionField_le_closure_adjoinVariables hPc (mem_tateFractionField_of_mem_adjoinVariables (hqR j))) ?_
    rcases j with l | k
    · exact Pc.div_mem (tateAlgebra_subset_closure_adjoinVariables hPc (hST l)) (tateAlgebra_subset_closure_adjoinVariables hPc hDT)
    · exact Pc.zero_mem
  · have e1 : ∑ j, corr j * z j = u := by
      rw [Fintype.sum_sum_type]
      simp only [hcorr, hz, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      have : ∑ l, S l / D * b l = (∑ l, S l * b l) / D := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hSe]; field_simp
    simp only [sub_mul, Finset.sum_sub_distrib, e1, ← hu, sub_self]
  · have e : q j - corr j - γ j = (q j - γ j) + -corr j := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_sub_rev]; exact (hqγ j).trans (half_lt_self hε)
    · rw [norm_neg]
      rcases j with l | k
      · exact lt_of_le_of_lt (hSle l) (half_lt_self hε)
      · simp [hcorr, hε]

end Desingularization.LogResolution.DeckTransformations.TateFractionField
