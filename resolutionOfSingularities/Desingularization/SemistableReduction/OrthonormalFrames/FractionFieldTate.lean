import Desingularization.SemistableReduction.OrthonormalFrames.BoundedDenominators
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateClosure
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def fractionFieldTate (P : Subfield H) (w : Fin m → H) : Subfield H := Subfield.closure (tateClosure P w : Set H)

lemma mem_fractionFieldTate_of_mem_tateClosure {x : H} (hx : x ∈ tateClosure P w) : x ∈ fractionFieldTate P w := Subfield.subset_closure hx

lemma mem_fractionFieldTate_of_mem_adjoinSubfield {x : H} (hx : x ∈ adjoinSubfield P w) : x ∈ fractionFieldTate P w := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_div_eq_of_mem_adjoinSubfield hx
  exact (fractionFieldTate P w).div_mem (mem_fractionFieldTate_of_mem_tateClosure (polynomialValues_le_tateClosure ha)) (mem_fractionFieldTate_of_mem_tateClosure (polynomialValues_le_tateClosure hb))

lemma fractionFieldTate_le_closure_adjoinSubfield {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinSubfield P w : Set H)) :
    fractionFieldTate P w ≤ Pc := Subfield.closure_le.2 (tateClosure_subset_closure_adjoinSubfield hPc)

lemma exists_div_eq_denom_ne_zero_of_mem_adjoinSubfield {r : H} (hr : r ∈ adjoinSubfield P w) :
    ∃ a ∈ polynomialValues P w, ∃ d ∈ polynomialValues P w, d ≠ 0 ∧ a / d = r := by
  obtain ⟨a, ha, d, hd, rfl⟩ := exists_div_eq_of_mem_adjoinSubfield hr
  by_cases hd0 : d = 0
  · exact ⟨0, (polynomialValues P w).zero_mem, 1, (polynomialValues P w).one_mem, one_ne_zero, by rw [hd0]; simp⟩
  · exact ⟨a, ha, d, hd, hd0, rfl⟩

lemma mem_subring_of_mem_tateClosure (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w) {A : Subring H}
    (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A) {x : H} (hx : x ∈ tateClosure P w) : x ∈ A :=
  hTA x _ (memTateAlgebra_norm_of_mem_tateClosure hP hG hx)

theorem exists_fractionFieldTate_relation_close {s : ℕ} {κ : Type} [Fintype κ] (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinSubfield P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    (t : κ → H) (ht : ∀ k, t k ∈ A ∧ ‖t k‖ ≤ 1) (γ : Fin s ⊕ κ → H) (hγP : ∀ j, γ j ∈ Pc)
    (hγ : ∑ j, γ j * Sum.elim b t j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin s ⊕ κ → H, (∀ j, r j ∈ fractionFieldTate P w ∧ r j ∈ Pc) ∧ ∑ j, r j * Sum.elim b t j = 0 ∧
      ∀ j, ‖r j - γ j‖ < ε := by
  classical
  set z := Sum.elim b t with hz
  have hzA : ∀ j, z j ∈ A ∧ ‖z j‖ ≤ 1 := by
    rintro (l | k)
    · exact hb l
    · exact ht k
  have hδ : 0 < ε / 2 := half_pos hε
  have hq : ∀ j, ∃ q ∈ adjoinSubfield P w, ‖γ j - q‖ < ε / 2 := by
    intro j
    have : γ j ∈ closure (adjoinSubfield P w : Set H) := by rw [← hPc]; exact hγP j
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 this _ hδ
    exact ⟨q, hq, by rwa [← dist_eq_norm]⟩
  choose q hqR hqγ using hq
  choose a ha d hd hd0 had using fun j => exists_div_eq_denom_ne_zero_of_mem_adjoinSubfield (hqR j)
  set D := ∏ j, d j with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hd0 j
  have hDT : D ∈ tateClosure P w := (tateClosure P w).prod_mem fun j _ => polynomialValues_le_tateClosure (hd j)
  have hDq : ∀ j, D * q j ∈ tateClosure P w := by
    intro j
    have e : D * q j = a j * ∏ k ∈ Finset.univ.erase j, d k := by
      rw [hD, ← had j, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)]
      field_simp [hd0 j]
    rw [e]
    exact (tateClosure P w).mul_mem (polynomialValues_le_tateClosure (ha j)) ((tateClosure P w).prod_mem fun k _ => polynomialValues_le_tateClosure (hd k))
  set u := ∑ j, q j * z j with hu
  have hDu : D * u ∈ A := by
    rw [hu, Finset.mul_sum]
    refine A.sum_mem fun j _ => ?_
    rw [← mul_assoc]
    exact A.mul_mem (mem_subring_of_mem_tateClosure hP hG hTA (hDq j)) (hzA j).1
  have hu_le : ‖u‖ ≤ ε / 2 := by
    have e : u = ∑ j, (q j - γ j) * z j := by
      rw [hu]; simp only [sub_mul, Finset.sum_sub_distrib, hγ, sub_zero]
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun j _ => ?_
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hzA j).2).trans (hqγ j).le
  obtain ⟨S, hS, hSe⟩ := hctl _ hDu
  have hST : ∀ l, S l ∈ tateClosure P w := fun l => mem_tateClosure_of_memTateAlgebra hG.1 (hS l)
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
  · refine (fractionFieldTate P w).sub_mem (mem_fractionFieldTate_of_mem_adjoinSubfield (hqR j)) ?_
    rcases j with l | k
    · exact (fractionFieldTate P w).div_mem (mem_fractionFieldTate_of_mem_tateClosure (hST l)) (mem_fractionFieldTate_of_mem_tateClosure hDT)
    · exact (fractionFieldTate P w).zero_mem
  · refine Pc.sub_mem (fractionFieldTate_le_closure_adjoinSubfield hPc (mem_fractionFieldTate_of_mem_adjoinSubfield (hqR j))) ?_
    rcases j with l | k
    · exact Pc.div_mem (tateClosure_subset_closure_adjoinSubfield hPc (hST l)) (tateClosure_subset_closure_adjoinSubfield hPc hDT)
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

end Desingularization.SemistableReduction.AffinoidFrames.TateClosure
